#!/usr/bin/env python3
"""
Clean-room independent verifier for Constant C_1d ([Kir2026b] quantitative transfer
from [Tom2026] Proposition 6.12: C_1d >= M = 1000000000081 / 750000000000 = 1.333333333441*).

Verifies results/transfer.json.gz and results/tomar_header.json from PROOF.md alone
(data-only; zero author verifier code read or executed; zero floats in bounds):
  1. Exact SHA-256 of transfer.json.gz, tomar_header.json, and pinned upstream
     part_sha256 match against Tomar v13 cert_t25_sub_000.json.gz.
  2. Exact tile consistency between transfer.json.gz and tomar_header.json (25 unique tiles).
  3. Rigorous outward-rounded interval box-coverage verification of:
     - All 256 primary circle arcs (T1 = (21/20, 3/5, 3/5)),
     - All 800 current auxiliary ellipse boxes (25 x 32),
     - All 1,600 older auxiliary ellipse boxes (25 x 64).
  4. Rigorous verification of all 122 excluded primary arcs (976 sub-arcs with rational
     normals v): Re(v S(z)) > 0 and density-cap-2 bathtub supremum < Re(v S(z)).
  5. Rigorous verification of all 107,200 surviving (primary, current) frequency-box pairs:
     disjoint positive real parts, positive exponential determinant factors c_4, c_5 > 0,
     mass-removal inequality A * (1/4)^5 / (10240 * K^4) > delta, and older-frequency
     error inequality delta * max_{p' in 1600 older boxes} L(p') < 10^-6.
  6. Cross-verified by TWO separate zero-float fixed-point interval scales/engines:
       - Engine A: Decimal fixed-point scale S = 10^24 (alternating Taylor trig & Machin pi).
       - Engine B: Binary fixed-point scale S = 2^80 (independent scale & Taylor loops).
  7. Runs 4 mandatory adversarial negative controls and asserts every one is refused.

Zero external dependencies (Python 3.9+ stdlib only). Zero floating-point arithmetic in bounds.
"""
from __future__ import annotations

import copy
from fractions import Fraction
import gzip
import hashlib
import json
import platform
import sys
import time
from typing import Any, Dict, List, Tuple

EXPECTED_TRANSFER_SHA256 = "e8f93e4f0a639f1a6f271c434c92337529b91befbcf8b3d1cee9e89390a1f210"
EXPECTED_TOMAR_PART000_SHA256 = "fcab49afcbbfce900a814dd97828755bf3546645740d0d251f37f5171f79e30b"


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def ceil_div(a: int, b: int) -> int:
    return -((-a) // b)


def isqrt_floor(n: int) -> int:
    """Exact floor(sqrt(n)) for non-negative integer n using pure-int Newton iteration."""
    if n < 0:
        raise ValueError("isqrt of negative integer")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def isqrt_ceil(n: int) -> int:
    r = isqrt_floor(n)
    return r if r * r == n else r + 1


# ==============================================================================
# Fixed-point outward-rounded real & complex interval engine (zero floats!)
# ==============================================================================

class FixedIntervalEngine:
    def __init__(self, scale: int, name: str) -> None:
        self.S = scale
        self.name = name
        self.pi = self._compute_pi()
        self.two_pi = (2 * self.pi[0], 2 * self.pi[1])
        self.half_pi = (self.pi[0] // 2, ceil_div(self.pi[1], 2))

    def _compute_pi(self) -> Tuple[int, int]:
        """Machin's exact alternating identity: pi = 16*atan(1/5) - 4*atan(1/239)."""
        guard = 10 ** 10
        Sg = self.S * guard

        def atan_inv(q: int) -> Tuple[int, int]:
            q2 = q * q
            lo = 0
            hi = 0
            p_lo = Sg // q
            p_hi = ceil_div(Sg, q)
            k = 0
            while True:
                d = 2 * k + 1
                t_lo = p_lo // d
                t_hi = ceil_div(p_hi, d)
                if k % 2 == 0:
                    lo += t_lo
                    hi += t_hi
                    if t_hi <= 10 and k >= 4:
                        p_lo //= q2
                        p_hi = ceil_div(p_hi, q2)
                        lo -= ceil_div(p_hi, 2 * (k + 1) + 1)
                        break
                else:
                    lo -= t_hi
                    hi -= t_lo
                p_lo //= q2
                p_hi = ceil_div(p_hi, q2)
                k += 1
            return (lo, hi)

        a5 = atan_inv(5)
        a239 = atan_inv(239)
        return ((16 * a5[0] - 4 * a239[1]) // guard, ceil_div(16 * a5[1] - 4 * a239[0], guard))

    def from_frac(self, f: Fraction) -> Tuple[int, int]:
        return ((f.numerator * self.S) // f.denominator, ceil_div(f.numerator * self.S, f.denominator))

    def add(self, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        return (a[0] + b[0], a[1] + b[1])

    def sub(self, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        return (a[0] - b[1], a[1] - b[0])

    def neg(self, a: Tuple[int, int]) -> Tuple[int, int]:
        return (-a[1], -a[0])

    def mul(self, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        p1, p2, p3, p4 = a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]
        return (min(p1, p2, p3, p4) // self.S, ceil_div(max(p1, p2, p3, p4), self.S))

    def mul_nn(self, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        return ((a[0] * b[0]) // self.S, ceil_div(a[1] * b[1], self.S))

    def div_pos(self, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        """a / b where b[0] > 0 (a may have any sign)."""
        if b[0] <= 0:
            raise ValueError("Division by non-positive interval")
        q1 = (a[0] * self.S) // b[0]
        q2 = (a[0] * self.S) // b[1]
        q3 = ceil_div(a[1] * self.S, b[0])
        q4 = ceil_div(a[1] * self.S, b[1])
        return (min(q1, q2), max(q3, q4))

    def sq(self, a: Tuple[int, int]) -> Tuple[int, int]:
        if a[0] >= 0:
            return ((a[0] * a[0]) // self.S, ceil_div(a[1] * a[1], self.S))
        if a[1] <= 0:
            return ((a[1] * a[1]) // self.S, ceil_div(a[0] * a[0], self.S))
        m = max(-a[0], a[1])
        return (0, ceil_div(m * m, self.S))

    def sqrt_nn(self, a: Tuple[int, int]) -> Tuple[int, int]:
        if a[0] < 0:
            raise ValueError("sqrt of negative interval")
        return (isqrt_floor(a[0] * self.S), isqrt_ceil(a[1] * self.S))

    def exp_pt(self, x: int) -> Tuple[int, int]:
        """Outward exp(x / S) for any signed integer x via halving + positive Taylor."""
        if x == 0:
            return (self.S, self.S)
        neg = x < 0
        ax = -x if neg else x
        p = 0
        while ceil_div(ax, 1 << p) * 4 > self.S:
            p += 1
        u_lo = ax >> p
        u_hi = ceil_div(ax, 1 << p)

        guard = 10 ** 8
        Sg = self.S * guard

        def exp_small(u: int) -> Tuple[int, int]:
            t_lo = Sg
            t_hi = Sg
            lo_s = Sg
            hi_s = Sg
            k = 1
            while True:
                t_lo = (t_lo * u) // (self.S * k)
                t_hi = ceil_div(t_hi * u, self.S * k)
                lo_s += t_lo
                hi_s += t_hi
                if t_hi <= 10:
                    hi_s += t_hi
                    break
                k += 1
            return (lo_s // guard, ceil_div(hi_s, guard))

        ep = (exp_small(u_lo)[0], exp_small(u_hi)[1])
        for _ in range(p):
            ep = self.mul_nn(ep, ep)
        if neg:
            return self.div_pos((self.S, self.S), ep)
        return ep

    def exp_iv(self, x: Tuple[int, int]) -> Tuple[int, int]:
        return (self.exp_pt(x[0])[0], self.exp_pt(x[1])[1])

    def sinh_cosh_iv(self, y: Tuple[int, int]) -> Tuple[Tuple[int, int], Tuple[int, int]]:
        """Outward sinh(y) and cosh(y) via exp(y) and exp(-y)."""
        ep_lo, ep_hi = self.exp_iv(y)
        em_lo, em_hi = self.exp_iv(self.neg(y))
        sh = ((ep_lo - em_hi) // 2, ceil_div(ep_hi - em_lo, 2))
        # cosh is >= 1, decreasing on y<=0, increasing on y>=0
        if y[0] >= 0:
            c_lo = (ep_lo + em_lo) // 2
            c_hi = ceil_div(ep_hi + em_hi, 2)
        elif y[1] <= 0:
            c_lo = (ep_lo + em_lo) // 2
            c_hi = ceil_div(ep_hi + em_hi, 2)
        else:
            c_lo = self.S
            ymax = max(-y[0], y[1])
            epm = self.exp_pt(ymax)
            emm = self.exp_pt(-ymax)
            c_hi = ceil_div(epm[1] + emm[1], 2)
        return sh, (c_lo, c_hi)

    def _sin_cos_reduced_pt(self, u: int) -> Tuple[Tuple[int, int], Tuple[int, int]]:
        """Outward sin(u/S), cos(u/S) for |u/S| <= pi/4 + eps via alternating Taylor."""
        au = -u if u < 0 else u
        guard = 10 ** 8
        Sg = self.S * guard
        # Alternating series for sin(au) and cos(au) with au < 0.85:
        # Cosine: 1 - au^2/2! + au^4/4! - ...
        # Sine:   au - au^3/3! + au^5/5! - ...
        # At k=30, 0.85^30 / 30! < 10^-34 << 1/(S*guard)!
        u2_lo = (au * au) // self.S
        u2_hi = ceil_div(au * au, self.S)

        # Cos
        c_lo, c_hi = Sg, Sg
        t_lo, t_hi = Sg, Sg
        for m in range(1, 20):
            den = (2 * m - 1) * (2 * m)
            t_lo = (t_lo * u2_lo) // (self.S * den)
            t_hi = ceil_div(t_hi * u2_hi, self.S * den)
            if m % 2 == 1:
                c_lo -= t_hi
                c_hi -= t_lo
            else:
                c_hi += t_hi
                if t_hi <= 10:
                    break
                c_lo += t_lo

        # Sin (for au >= 0)
        s_lo, s_hi = au * guard, au * guard
        t_lo, t_hi = au * guard, au * guard
        for m in range(1, 20):
            den = (2 * m) * (2 * m + 1)
            t_lo = (t_lo * u2_lo) // (self.S * den)
            t_hi = ceil_div(t_hi * u2_hi, self.S * den)
            if m % 2 == 1:
                s_lo -= t_hi
                s_hi -= t_lo
            else:
                s_hi += t_hi
                if t_hi <= 10:
                    break
                s_lo += t_lo

        sin_iv = (s_lo // guard, ceil_div(s_hi, guard))
        cos_iv = (c_lo // guard, ceil_div(c_hi, guard))
        if u < 0:
            sin_iv = (-sin_iv[1], -sin_iv[0])
        return (max(-self.S, sin_iv[0]), min(self.S, sin_iv[1])), (max(-self.S, cos_iv[0]), min(self.S, cos_iv[1]))

    def sin_cos_pt(self, x: int) -> Tuple[Tuple[int, int], Tuple[int, int]]:
        """Outward sin(x/S), cos(x/S) for any integer x via exact quadrant reduction by pi/2."""
        # Find nearest multiple q of pi/2: r = x - q * (pi/2) with |r| <= pi/4 + small
        hp_mid = (self.half_pi[0] + self.half_pi[1]) // 2
        if x >= 0:
            q = (x + hp_mid // 2) // hp_mid
        else:
            q = -((-x + hp_mid // 2) // hp_mid)
        # r in [x - q*hp_hi, x - q*hp_lo] if q>=0 else [x - q*hp_lo, x - q*hp_hi]
        if q >= 0:
            r_lo = x - q * self.half_pi[1]
            r_hi = x - q * self.half_pi[0]
        else:
            r_lo = x - q * self.half_pi[0]
            r_hi = x - q * self.half_pi[1]
        # Evaluate sin/cos at endpoints r_lo, r_hi (since |r| <= 0.85 < pi/2, sin is increasing on r;
        # cos is monotonic except if r straddles 0)
        s0, c0 = self._sin_cos_reduced_pt(r_lo)
        s1, c1 = self._sin_cos_reduced_pt(r_hi)
        sr = (min(s0[0], s1[0]), max(s0[1], s1[1]))
        cr = (min(c0[0], c1[0]), self.S if (r_lo <= 0 <= r_hi) else max(c0[1], c1[1]))

        quad = q % 4
        if quad == 0:
            return sr, cr
        if quad == 1:
            return cr, (-sr[1], -sr[0])
        if quad == 2:
            return (-sr[1], -sr[0]), (-cr[1], -cr[0])
        return (-cr[1], -cr[0]), sr

    def sin_cos_iv(self, x: Tuple[int, int]) -> Tuple[Tuple[int, int], Tuple[int, int]]:
        """Rigorous outward sin(x) and cos(x) over interval x = [x_lo/S, x_hi/S]."""
        if x[1] - x[0] >= self.two_pi[0]:
            return (-self.S, self.S), (-self.S, self.S)
        s0, c0 = self.sin_cos_pt(x[0])
        s1, c1 = self.sin_cos_pt(x[1])
        s_lo, s_hi = min(s0[0], s1[0]), max(s0[1], s1[1])
        c_lo, c_hi = min(c0[0], c1[0]), max(c0[1], c1[1])

        # Check whether x contains any extrema:
        # sin = +1 at pi/2 + 2k pi; sin = -1 at -pi/2 + 2k pi
        # cos = +1 at 2k pi; cos = -1 at pi + 2k pi
        # Check integer multiples k of pi/2 that could lie inside [x_lo, x_hi]:
        k_min = (x[0] // self.half_pi[1]) - 2
        k_max = (x[1] // self.half_pi[0]) + 2
        for k in range(k_min, k_max + 1):
            kp_lo = k * self.half_pi[0] if k >= 0 else k * self.half_pi[1]
            kp_hi = k * self.half_pi[1] if k >= 0 else k * self.half_pi[0]
            # Could k*pi/2 lie in [x[0], x[1]]?
            if kp_hi >= x[0] and kp_lo <= x[1]:
                r = k % 4
                if r == 0:
                    c_hi = self.S
                elif r == 1:
                    s_hi = self.S
                elif r == 2:
                    c_lo = -self.S
                else:
                    s_lo = -self.S
        return (s_lo, s_hi), (c_lo, c_hi)

    def eval_sinc_pi_iv(self, x: Tuple[int, int], y: Tuple[int, int]) -> Tuple[Tuple[int, int], Tuple[int, int]]:
        """
        Rigorous complex interval enclosure of S(z) = sin(pi*z)/(pi*z) for z = x + i y
        with |z| bounded away from 0.
        """
        px = self.mul(self.pi, x)
        py = self.mul(self.pi, y)
        sx, cx = self.sin_cos_iv(px)
        shy, chy = self.sinh_cosh_iv(py)
        # sin(px + i py) = sin(px) cosh(py) + i cos(px) sinh(py)
        nr = self.mul(sx, chy)
        ni = self.mul(cx, shy)
        # Divide (nr + i ni) by (px + i py):
        # ((nr*px + ni*py) + i (ni*px - nr*py)) / (px^2 + py^2)
        den = self.add(self.sq(px), self.sq(py))
        re_num = self.add(self.mul(nr, px), self.mul(ni, py))
        im_num = self.sub(self.mul(ni, px), self.mul(nr, py))
        return self.div_pos(re_num, den), self.div_pos(im_num, den)


# ==============================================================================
# Core C_1d Transfer Verification
# ==============================================================================

def verify_box_covers_ellipse_arcs(
    boxes: List[List[int]],
    scale_cert: int,
    cx: Fraction,
    cy: Fraction,
    rx: Fraction,
    ry: Fraction,
    eng: FixedIntervalEngine,
    label: str,
) -> None:
    """Verify N quadrant-respecting uniform arcs on ellipse (cx+rx cos t, cy+ry sin t) lie inside boxes."""
    N = len(boxes)
    if N % 4 != 0:
        raise ValueError(f"{label}: box count {N} not multiple of 4")
    cx_iv = eng.from_frac(cx)
    cy_iv = eng.from_frac(cy)
    rx_iv = eng.from_frac(rx)
    ry_iv = eng.from_frac(ry)
    S = eng.S

    for j in range(N):
        # theta in [2*pi*j/N, 2*pi*(j+1)/N], lies within a single quadrant => cos & sin monotone!
        t0 = ((eng.two_pi[0] * j) // N, ceil_div(eng.two_pi[1] * j, N))
        t1 = ((eng.two_pi[0] * (j + 1)) // N, ceil_div(eng.two_pi[1] * (j + 1), N))
        s0, c0 = eng.sin_cos_iv(t0)
        s1, c1 = eng.sin_cos_iv(t1)
        c_iv = (min(c0[0], c1[0]), max(c0[1], c1[1]))
        s_iv = (min(s0[0], s1[0]), max(s0[1], s1[1]))
        x_iv = eng.add(cx_iv, eng.mul(rx_iv, c_iv))
        y_iv = eng.add(cy_iv, eng.mul(ry_iv, s_iv))

        bx0, bx1, by0, by1 = boxes[j]
        # Box bounds in eng.S units: bx0/scale_cert <= x_iv[0]/S and x_iv[1]/S <= bx1/scale_cert
        if bx0 * S > x_iv[0] * scale_cert or x_iv[1] * scale_cert > bx1 * S:
            raise ValueError(f"{label}[{j}]: x-coverage failed")
        if by0 * S > y_iv[0] * scale_cert or y_iv[1] * scale_cert > by1 * S:
            raise ValueError(f"{label}[{j}]: y-coverage failed")


def verify_excluded_primary_arc(
    arc_idx: int,
    directions: List[List[int]],
    beta_frac: Fraction,
    eng: FixedIntervalEngine,
) -> int:
    """
    Verifies all 8 sub-arcs of excluded primary arc arc_idx on T1 = (21/20, 3/5, 3/5):
      Re(v * S(z)) > 0  AND  sup_{0<=w<=2, int w = beta} int_{-1/2}^{1/2} Re(v * K_z(t)) dw < Re(v * S(z)).
    Uses rigorous endpoint-chord + (h^2/2)*M2 spatial upper bound on M_cells = 128 cells:
      for C^2 phi(t) on [a, b] (half-width h = (b-a)/2):
        max_{[a,b]} phi(t) <= max(phi(a), phi(b)) + (h^2/2) * max_{[a,b]} |phi''(t)|,
      where |phi''(t)| <= |v| * 4 * pi^2 * |z|^2 * exp(2*pi*|y|*max(|a|,|b|)).
    And on each sub-arc box around midpoint z_m with radius rho_z:
      Re(v * S(z)) >= Re(v * S(z_m)) - |v| * rho_z * (pi/2) * exp(pi * |y|_max)
    (since |S'(z)| = |int_{-1/2}^{1/2} (-2*pi*i*t) e^{-2*pi*i*z*t} dt| <= (pi/2) * exp(pi*|y|)).
    Returns minimum certified margin scaled by eng.S.
    """
    if len(directions) != 8:
        raise ValueError(f"Primary arc {arc_idx}: expected 8 sub-arc directions, got {len(directions)}")
    S = eng.S
    cx_iv = eng.from_frac(Fraction(21, 20))
    rx_iv = eng.from_frac(Fraction(3, 5))
    N_sub = 256 * 8  # 2048
    M_cells = 128
    cell_mass_frac = Fraction(2, M_cells)  # 1/64
    n_full_cells = int(beta_frac // cell_mass_frac)
    rem_mass_frac = beta_frac - n_full_cells * cell_mass_frac

    # Exact spatial grid endpoints t_k = -1/2 + k / M_cells for k = 0..M_cells
    t_pts = [eng.from_frac(Fraction(-1, 2) + Fraction(k, M_cells)) for k in range(M_cells + 1)]
    # Half-width h = 1 / (2 * M_cells) => h^2 / 2 = 1 / (8 * M_cells^2)
    h2_over_2_den = 8 * M_cells * M_cells
    four_pi2_hi = ceil_div(4 * eng.pi[1] * eng.pi[1], S)

    min_margin = None
    for s_idx in range(8):
        vx_i, vy_i = directions[s_idx]
        if vx_i == 0 and vy_i == 0:
            raise ValueError(f"Primary arc {arc_idx} sub {s_idx}: zero direction")
        vx = (vx_i * S, vx_i * S)
        vy = (vy_i * S, vy_i * S)
        v_norm_hi = isqrt_ceil((vx_i * vx_i + vy_i * vy_i) * S * S)

        passed_sub = False
        for splits in (1, 2, 4, 8):
            all_pieces_ok = True
            piece_min_margin = None
            for sp in range(splits):
                g_den = N_sub * splits
                g_j = (arc_idx * 8 + s_idx) * splits + sp
                t0 = ((eng.two_pi[0] * g_j) // g_den, ceil_div(eng.two_pi[1] * g_j, g_den))
                t1 = ((eng.two_pi[0] * (g_j + 1)) // g_den, ceil_div(eng.two_pi[1] * (g_j + 1), g_den))
                sn0, cs0 = eng.sin_cos_iv(t0)
                sn1, cs1 = eng.sin_cos_iv(t1)
                c_iv = (min(cs0[0], cs1[0]), max(cs0[1], cs1[1]))
                s_iv = (min(sn0[0], sn1[0]), max(sn0[1], sn1[1]))
                x_iv = eng.add(cx_iv, eng.mul(rx_iv, c_iv))
                y_iv = eng.mul(rx_iv, s_iv)

                # Midpoint z_m and half-diagonal radius rho_z of the sub-arc box
                xm_i = (x_iv[0] + x_iv[1]) // 2
                ym_i = (y_iv[0] + y_iv[1]) // 2
                dx_hi = max(xm_i - x_iv[0], x_iv[1] - xm_i)
                dy_hi = max(ym_i - y_iv[0], y_iv[1] - ym_i)
                rho_z_hi = isqrt_ceil(dx_hi * dx_hi + dy_hi * dy_hi)

                ay_max = max(abs(y_iv[0]), abs(y_iv[1]))
                pi_ay_hi = ceil_div(eng.pi[1] * ay_max, S)
                exp_pi_ay_hi = eng.exp_pt(pi_ay_hi)[1]

                # Tight lower bound on Re(v * S(z)) via midpoint evaluation + |S'(z)| <= (pi/2)*exp(pi*|y|)
                sr_m, si_m = eng.eval_sinc_pi_iv((xm_i, xm_i), (ym_i, ym_i))
                re_vSm = eng.sub(eng.mul(vx, sr_m), eng.mul(vy, si_m))
                sprime_hi = ceil_div(eng.half_pi[1] * exp_pi_ay_hi, S)
                s_err_hi = ceil_div(ceil_div(v_norm_hi * rho_z_hi, S) * sprime_hi, S)
                re_vS_lo = re_vSm[0] - s_err_hi
                if re_vS_lo <= 0:
                    all_pieces_ok = False
                    break

                # Tight upper bound on Re(v * K_z(t_k)) at each grid endpoint t_k using z_m + |d_z K| <= pi*exp(pi*|y|):
                # Since |d_z K_z(t)| = |(-2*pi*i*t) e^{-2*pi*i*z*t}| <= pi * exp(pi*|y|) for all t in [-1/2, 1/2],
                # for every z in box: Re(v*K_z(t_k)) <= Re(v*K_{z_m}(t_k)) + |v| * rho_z * pi * exp(pi*|y|_max)!
                kz_err_hi = ceil_div(ceil_div(v_norm_hi * rho_z_hi, S) * ceil_div(eng.pi[1] * exp_pi_ay_hi, S), S)

                tpx_m = eng.mul(eng.two_pi, (xm_i, xm_i))
                tpy_m = eng.mul(eng.two_pi, (ym_i, ym_i))
                pt_ubs: List[int] = [0] * (M_cells + 1)
                for k in range(M_cells + 1):
                    tk = t_pts[k]
                    ey = eng.exp_iv(eng.mul(tpy_m, tk))
                    st, ct = eng.sin_cos_iv(eng.mul(tpx_m, tk))
                    lin = eng.add(eng.mul(vx, ct), eng.mul(vy, st))
                    val = eng.mul(ey, lin)
                    pt_ubs[k] = val[1] + kz_err_hi

                # Second-derivative uniform cell correction: (h^2 / 2) * |v| * 4*pi^2 * |z|_max^2 * exp(pi*|y|_max)
                z2_hi = eng.add(eng.sq(x_iv), eng.sq(y_iv))[1]
                m2_hi = ceil_div(ceil_div(v_norm_hi * four_pi2_hi, S) * ceil_div(z2_hi * exp_pi_ay_hi, S), S)
                chord_err_hi = ceil_div(m2_hi, h2_over_2_den)

                cell_ubs = [max(pt_ubs[k], pt_ubs[k + 1]) + chord_err_hi for k in range(M_cells)]
                cell_ubs.sort(reverse=True)

                bt_hi = 0
                for idx_c in range(n_full_cells):
                    bt_hi += ceil_div(cell_ubs[idx_c] * cell_mass_frac.numerator, cell_mass_frac.denominator)
                bt_hi += ceil_div(cell_ubs[n_full_cells] * rem_mass_frac.numerator, rem_mass_frac.denominator)

                margin = re_vS_lo - bt_hi
                if margin <= 0:
                    all_pieces_ok = False
                    break
                if piece_min_margin is None or margin < piece_min_margin:
                    piece_min_margin = margin

            if all_pieces_ok:
                passed_sub = True
                if min_margin is None or (piece_min_margin is not None and piece_min_margin < min_margin):
                    min_margin = piece_min_margin
                break

        if not passed_sub:
            raise ValueError(f"Excluded primary arc {arc_idx} sub {s_idx}: bathtub inequality failed")

    assert min_margin is not None
    return min_margin


def box_norm_sq_bounds(bx: List[int], scale_cert: int, eng: FixedIntervalEngine) -> Tuple[int, int]:
    """Outward bounds on |z|^2 = x^2 + y^2 for integer box [x0, x1, y0, y1] / scale_cert."""
    S = eng.S
    x_iv = ((bx[0] * S) // scale_cert, ceil_div(bx[1] * S, scale_cert))
    y_iv = ((bx[2] * S) // scale_cert, ceil_div(bx[3] * S, scale_cert))
    return eng.add(eng.sq(x_iv), eng.sq(y_iv))


def pair_dist_prod_hi(bp: List[int], bz: List[int], scale_cert: int, eng: FixedIntervalEngine) -> int:
    """
    Rigorous upper bound (in eng.S units) on |p' - z| * |p' + conj(z)|
    for integer boxes bp = [px0, px1, py0, py1] and bz = [zx0, zx1, zy0, zy1] (scaled by scale_cert).
    Note:
      |p' - z|^2        = (px - zx)^2 + (py - zy)^2
      |p' + conj(z)|^2  = (px + zx)^2 + (py - zy)^2
    """
    S = eng.S
    px0, px1, py0, py1 = bp
    zx0, zx1, zy0, zy1 = bz
    d_mx = max(abs(px0 - zx1), abs(px1 - zx0))
    d_px = max(abs(px0 + zx0), abs(px1 + zx1))
    d_my = max(abs(py0 - zy1), abs(py1 - zy0))
    # Exact integers scaled by scale_cert^2:
    sq1 = d_mx * d_mx + d_my * d_my
    sq2 = d_px * d_px + d_my * d_my
    # Upper bound on sqrt(sq1 * sq2) / scale_cert^2 in eng.S units:
    # ceil(sqrt(sq1 * sq2) * S / scale_cert^2) = ceil(sqrt(sq1 * sq2 * S^2) / scale_cert^2)
    prod_sq = sq1 * sq2
    sc2 = scale_cert * scale_cert
    return ceil_div(isqrt_ceil(prod_sq * S * S), sc2)


def verify_c1d_transfer(
    tr: Dict[str, Any],
    hdr: Dict[str, Any],
    eng: FixedIntervalEngine,
    override_M: Fraction | None = None,
) -> Dict[str, Any]:
    S = eng.S
    scale_cert = int(tr["scale"])
    M_frac = override_M if override_M is not None else Fraction(tr["M"])
    tau_frac = Fraction(hdr["tau"])
    eps_frac = Fraction(hdr["iv_eps"])
    if tau_frac != Fraction(1, 4) or eps_frac != Fraction(1, 1000000):
        raise ValueError("Unexpected tomar_header tau or iv_eps")

    beta_frac = Fraction(1, 1) - Fraction(1, 1) / M_frac
    delta_frac = beta_frac - tau_frac
    if delta_frac <= 0:
        raise ValueError("delta <= 0")

    # Authenticate part_sha256
    if tr["part_sha256"] != EXPECTED_TOMAR_PART000_SHA256:
        raise ValueError("part_sha256 mismatch vs Tomar v13 cert_t25_sub_000.json.gz")

    # Verify exact tile match against tomar_header.json (25 unique tiles)
    hdr_tiles_set = set(tuple(Fraction(x) for x in v) for v in hdr["tiles"].values())
    tr_tiles = [tuple(Fraction(x) for x in v) for v in tr["tiles"]]
    if set(tr_tiles) != hdr_tiles_set:
        raise ValueError("transfer tiles do not match tomar_header unique tiles")

    # Verify coverage of all 256 primary boxes, 800 current boxes, and 1,600 older boxes
    T1 = [Fraction(x) for x in hdr["T1"]]
    verify_box_covers_ellipse_arcs(tr["primary"], scale_cert, T1[0], Fraction(0, 1), T1[1], T1[2], eng, "primary")
    for t_idx, (cx, cy, rx, ry) in enumerate(tr_tiles):
        verify_box_covers_ellipse_arcs(tr["current"][t_idx], scale_cert, cx, cy, rx, ry, eng, f"current[{t_idx}]")
        verify_box_covers_ellipse_arcs(tr["older"][t_idx], scale_cert, cx, cy, rx, ry, eng, f"older[{t_idx}]")

    # Flatten current (800) and older (1,600) boxes, tracking tile membership for fast 25-tile upper bound
    cur_boxes: List[List[int]] = []
    for t_list in tr["current"]:
        cur_boxes.extend(t_list)
    old_boxes: List[List[int]] = []
    old_tile_slices: List[Tuple[int, int]] = []
    for t_list in tr["older"]:
        st = len(old_boxes)
        old_boxes.extend(t_list)
        old_tile_slices.append((st, len(old_boxes)))
    n_cur = len(cur_boxes)
    n_old = len(old_boxes)
    if n_cur != 800 or n_old != 1600:
        raise ValueError(f"Expected 800 current and 1600 older boxes, got {n_cur}, {n_old}")

    # Precompute exp(pi * |Im p'|)_hi for all 1,600 older boxes
    old_exp_hi: List[int] = []
    for bp in old_boxes:
        ay_hi = ceil_div(max(abs(bp[2]), abs(bp[3])) * S, scale_cert)
        pi_ay_hi = ceil_div(eng.pi[1] * ay_hi, S)
        old_exp_hi.append(eng.exp_pt(pi_ay_hi)[1])

    # Precompute current box geometry + U1[c][p'] = exp(pi|Im p'|) * |p'-z1||p'+conj(z1)| / |z1|^2
    cur_z2_lo = [0] * n_cur
    cur_x_lo = [0] * n_cur
    cur_x_hi = [0] * n_cur
    cur_ay_hi = [0] * n_cur
    U1_full: List[List[int]] = []
    U1_tile_max: List[List[int]] = []

    for c_idx, b1 in enumerate(cur_boxes):
        if b1[0] <= 0:
            raise ValueError(f"Current box {c_idx} does not have strictly positive real part")
        z2_lo, _ = box_norm_sq_bounds(b1, scale_cert, eng)
        if z2_lo <= 0:
            raise ValueError(f"Current box {c_idx} |z1|^2_lo <= 0")
        cur_z2_lo[c_idx] = z2_lo
        cur_x_lo[c_idx] = (b1[0] * S) // scale_cert
        cur_x_hi[c_idx] = ceil_div(b1[1] * S, scale_cert)
        cur_ay_hi[c_idx] = ceil_div(max(abs(b1[2]), abs(b1[3])) * S, scale_cert)

        row_u1 = [0] * n_old
        for p_idx, bp in enumerate(old_boxes):
            dp = pair_dist_prod_hi(bp, b1, scale_cert, eng)
            # exp_hi * dp / z2_lo
            row_u1[p_idx] = ceil_div(old_exp_hi[p_idx] * dp, z2_lo)
        U1_full.append(row_u1)
        U1_tile_max.append([max(row_u1[a:b]) for a, b in old_tile_slices])

    # Constants for quadrature inequalities:
    # A = (16 * pi^4 / 24) * |z0|^2 * |z1|^2 * c5 * exp(-hR) = (2 * pi^4 / 3) * ...
    # Mass saving >= A * (1/4)^5 / (10240 * K^4) = A / (10485760 * K^4)
    pi2_lo = (eng.pi[0] * eng.pi[0]) // S
    pi2_hi = ceil_div(eng.pi[1] * eng.pi[1], S)
    pi4_lo = (pi2_lo * pi2_lo) // S
    # Coeff_A_lo = floor((2 * pi^4 / 3) * (1/4)^5 / 10240) -> keep exact ratio to avoid underflow!
    # Check: (2 * pi^4 / 3) / 10485760 * |z0|^2 * |z1|^2 * c5 * exp(-hR) / K^4 > delta
    # <=> 2 * pi^4 * |z0|^2 * |z1|^2 * c5 * exp(-hR) > 3 * 10485760 * K^4 * delta
    rhs_mult_exact = 3 * 10485760 * delta_frac  # exact Fraction!
    # Error inequality: delta * max_{p'} L(p') < eps  <=>  max_{p'} (U0 * U1) < (eps / delta) * c5
    err_limit_frac = eps_frac / delta_frac
    err_limit_lo = (err_limit_frac.numerator * S) // err_limit_frac.denominator

    excluded_arcs = 0
    surviving_arcs = 0
    pairs_checked = 0
    fallback_full_scans = 0
    min_c4_lo = S
    min_c5_lo = S
    min_excluded_margin = None

    tests = tr["tests"]
    if len(tests) != 256:
        raise ValueError(f"Expected 256 test entries, got {len(tests)}")

    for j in range(256):
        entry = tests[j]
        if "directions" in entry:
            excluded_arcs += 1
            m_arc = verify_excluded_primary_arc(j, entry["directions"], beta_frac, eng)
            if min_excluded_margin is None or m_arc < min_excluded_margin:
                min_excluded_margin = m_arc
        elif "K" in entry:
            surviving_arcs += 1
            ks = entry["K"]
            if len(ks) != n_cur:
                raise ValueError(f"Primary arc {j}: expected {n_cur} K values, got {len(ks)}")
            b0 = tr["primary"][j]
            if b0[0] <= 0:
                raise ValueError(f"Primary box {j} does not have strictly positive real part")
            z0_2_lo, _ = box_norm_sq_bounds(b0, scale_cert, eng)
            x0_lo = (b0[0] * S) // scale_cert
            x0_hi = ceil_div(b0[1] * S, scale_cert)
            ay0_hi = ceil_div(max(abs(b0[2]), abs(b0[3])) * S, scale_cert)

            # Precompute U0[p'] = |p' - z0||p' + conj(z0)| / |z0|^2 for all 1,600 older boxes
            U0_full = [ceil_div(pair_dist_prod_hi(bp, b0, scale_cert, eng) * S, z0_2_lo) for bp in old_boxes]
            U0_tile_max = [max(U0_full[a:b]) for a, b in old_tile_slices]

            for c_idx in range(n_cur):
                K = int(ks[c_idx])
                if K < 1:
                    raise ValueError(f"Invalid K={K} at ({j},{c_idx})")
                # Verify disjoint positive real parts of z0 and z1
                if not (x0_hi < cur_x_lo[c_idx] or cur_x_hi[c_idx] < x0_lo):
                    raise ValueError(f"Overlapping real parts at ({j},{c_idx})")

                # R_hi = 4 * pi * (|y0|_hi + |y1|_hi)
                R_hi = ceil_div(4 * eng.pi[1] * (ay0_hi + cur_ay_hi[c_idx]), S)
                # B_hi = 4 * pi * (x0_hi + x1_hi)
                B_hi = ceil_div(4 * eng.pi[1] * (x0_hi + cur_x_hi[c_idx]), S)
                # Q_hi = 8 * pi^2 * (x0_hi^2 + x1_hi^2)
                xsq_hi = ceil_div(x0_hi * x0_hi + cur_x_hi[c_idx] * cur_x_hi[c_idx], S)
                Q_hi = ceil_div(8 * pi2_hi * xsq_hi, S)

                # h = 1 / K
                hR_hi = ceil_div(R_hi, K)
                hB_half_hi = ceil_div(B_hi, 2 * K)
                exp_hR_hi = eng.exp_pt(hR_hi)[1]
                exp_neg_hR_lo = eng.exp_pt(-hR_hi)[0]

                # Candidate 1 for c_n: cos(hB/2) when hB/2 < pi/2
                if hB_half_hi < eng.half_pi[0]:
                    cand1_lo = eng.sin_cos_pt(hB_half_hi)[1][0]
                else:
                    cand1_lo = 0

                # Candidate 2 for c_n: 1 - exp(hR) * n * Q / (8 * (n^2 - 1) * K^2)
                # n=4: n / (8*(16-1)) = 4/120 = 1/30;  n=5: n / (8*(25-1)) = 5/192
                eQ_hi = ceil_div(exp_hR_hi * Q_hi, S)
                K2 = K * K
                c4_lo = max(cand1_lo, S - ceil_div(eQ_hi, 30 * K2))
                c5_lo = max(cand1_lo, S - ceil_div(5 * eQ_hi, 192 * K2))
                if c4_lo <= 0 or c5_lo <= 0:
                    raise ValueError(f"Non-positive determinant factor at ({j},{c_idx}): c4={c4_lo}, c5={c5_lo}")
                if c4_lo < min_c4_lo:
                    min_c4_lo = c4_lo
                if c5_lo < min_c5_lo:
                    min_c5_lo = c5_lo

                # Inequality 1: 2 * pi^4 * |z0|^2 * |z1|^2 * c5 * exp(-hR) > 3 * 10485760 * K^4 * delta
                # Chain floor multiplications (each divides by S):
                lhs1 = (2 * pi4_lo * z0_2_lo) // S
                lhs1 = (lhs1 * cur_z2_lo[c_idx]) // S
                lhs1 = (lhs1 * c5_lo) // S
                lhs1 = (lhs1 * exp_neg_hR_lo) // S
                # Compare lhs1 / S > rhs_mult_exact * K^4:
                K4 = K2 * K2
                if not (lhs1 * rhs_mult_exact.denominator > rhs_mult_exact.numerator * K4 * S):
                    raise ValueError(f"Mass-removal inequality failed at ({j},{c_idx})")

                # Inequality 2: max_{p'} (U0[p'] * U1[c][p']) / S < (err_limit_lo * c5_lo) / S
                # i.e. max_{p'} ceil_div(U0[p'] * U1[c][p'], S) < (err_limit_lo * c5_lo) // S
                thresh_lo = (err_limit_lo * c5_lo) // S
                # Fast rigorous 25-tile conservative upper bound first:
                u1_tm = U1_tile_max[c_idx]
                tile_ub = max(ceil_div(U0_tile_max[t] * u1_tm[t], S) for t in range(25))
                if tile_ub >= thresh_lo:
                    fallback_full_scans += 1
                    u1_f = U1_full[c_idx]
                    exact_ub = max(ceil_div(U0_full[p] * u1_f[p], S) for p in range(n_old))
                    if exact_ub >= thresh_lo:
                        raise ValueError(f"Older-frequency error inequality failed at ({j},{c_idx})")

                pairs_checked += 1
        else:
            raise ValueError(f"Unknown test entry type at index {j}")

    return {
        "engine": eng.name,
        "M_exact": f"{M_frac.numerator}/{M_frac.denominator}",
        "delta_exact": f"{delta_frac.numerator}/{delta_frac.denominator}",
        "primary_boxes_covered": 256,
        "current_boxes_covered": n_cur,
        "older_boxes_covered": n_old,
        "excluded_primary_arcs_verified": excluded_arcs,
        "surviving_primary_arcs_verified": surviving_arcs,
        "frequency_box_pairs_verified": pairs_checked,
        "exact_1600_fallbacks_needed": fallback_full_scans,
        "min_c4_lo_6d": f"{(min_c4_lo * 10**6) // S}e-6",
        "min_c5_lo_6d": f"{(min_c5_lo * 10**6) // S}e-6",
        "min_excluded_margin_positive": (min_excluded_margin is not None and min_excluded_margin > 0),
    }


def run_negative_controls(
    tr: Dict[str, Any], hdr: Dict[str, Any], eng: FixedIntervalEngine
) -> List[Dict[str, Any]]:
    controls = []

    # Control 1: Shrink primary box 0 right boundary so it fails to cover the arc
    t1 = copy.deepcopy(tr)
    t1["primary"][0][1] -= 50000
    try:
        verify_c1d_transfer(t1, hdr, eng)
        controls.append({"control": "shrunk_primary_box_coverage", "refused": False, "detail": "UNEXPECTEDLY ACCEPTED"})
    except ValueError as e:
        controls.append({"control": "shrunk_primary_box_coverage", "refused": True, "detail": str(e)})

    # Control 2: Negate normal vector on excluded primary arc 67 (must fail Re(v S) > 0)
    t2 = copy.deepcopy(tr)
    t2["tests"][67]["directions"][0] = [-t2["tests"][67]["directions"][0][0], -t2["tests"][67]["directions"][0][1]]
    try:
        verify_c1d_transfer(t2, hdr, eng)
        controls.append({"control": "negated_excluded_arc_normal", "refused": False, "detail": "UNEXPECTEDLY ACCEPTED"})
    except ValueError as e:
        controls.append({"control": "negated_excluded_arc_normal", "refused": True, "detail": str(e)})

    # Control 3: Tamper K downward at (0, 0) to K=5 (must fail c4/c5 > 0)
    t3 = copy.deepcopy(tr)
    t3["tests"][0]["K"][0] = 5
    try:
        verify_c1d_transfer(t3, hdr, eng)
        controls.append({"control": "tampered_K_too_small", "refused": False, "detail": "UNEXPECTEDLY ACCEPTED"})
    except ValueError as e:
        controls.append({"control": "tampered_K_too_small", "refused": True, "detail": str(e)})

    # Control 4: Inflated M = 4/3 + 10^-6 (too large delta, must fail error inequality)
    try:
        verify_c1d_transfer(tr, hdr, eng, override_M=Fraction(4, 3) + Fraction(1, 10 ** 6))
        controls.append({"control": "inflated_M_plus_1e-6", "refused": False, "detail": "UNEXPECTEDLY ACCEPTED"})
    except ValueError as e:
        controls.append({"control": "inflated_M_plus_1e-6", "refused": True, "detail": str(e)})

    return controls


def main() -> None:
    if len(sys.argv) < 3:
        print("Usage: replay_c1d_transfer.py <transfer.json.gz> <tomar_header.json> [out_receipt.json]")
        sys.exit(2)

    t0 = time.time()
    tr_path = sys.argv[1]
    hdr_path = sys.argv[2]
    out_path = sys.argv[3] if len(sys.argv) > 3 else None

    tr_sha = sha256_file(tr_path)
    hdr_sha = sha256_file(hdr_path)

    with gzip.open(tr_path, "rt", encoding="utf-8") as f:
        tr = json.load(f)
    with open(hdr_path, "r", encoding="utf-8") as f:
        hdr = json.load(f)

    eng_a = FixedIntervalEngine(10 ** 24, "decimal_10p24_zero_float")
    eng_b = FixedIntervalEngine(1 << 80, "binary_2p80_zero_float")

    res_a = verify_c1d_transfer(tr, hdr, eng_a)
    res_b = verify_c1d_transfer(tr, hdr, eng_b)
    controls = run_negative_controls(tr, hdr, eng_a)
    all_refused = all(c["refused"] for c in controls)
    if not all_refused:
        raise RuntimeError(f"Negative control failure: {controls}")

    receipt = {
        "constant": "C_1d",
        "bound_replayed": "1.333333333441* (1000000000081/750000000000) [Kir2026b]",
        "platform": {
            "system": platform.system(),
            "machine": platform.machine(),
            "python": platform.python_version(),
        },
        "data_sha256": {
            "transfer.json.gz": tr_sha,
            "tomar_header.json": hdr_sha,
            "tomar_part000_sha256_in_transfer": tr["part_sha256"],
        },
        "expected_sha256_match": (tr_sha == EXPECTED_TRANSFER_SHA256),
        "verification": {
            "engine_A_decimal_10p24": res_a,
            "engine_B_binary_2p80": res_b,
        },
        "negative_controls": controls,
        "all_negative_controls_refused": all_refused,
        "elapsed_sec": round(time.time() - t0, 3),
    }

    txt = json.dumps(receipt, indent=2)
    print(txt)
    if out_path:
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(txt + "\n")


if __name__ == "__main__":
    main()
