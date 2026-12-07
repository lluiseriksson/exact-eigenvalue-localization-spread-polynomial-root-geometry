#!/usr/bin/env python3
"""35-digit mpmath coordinate generator for Figure 1 of the manuscript.

Panel (A): Brauer Ovals of Cassini |z - 1|*|z + 1| = R^2 versus the two Gershgorin circles
           |z - 1| = R and |z + 1| = R (centers c = +-1) across the pinching bifurcation:
           R = 0.70 (two disconnected ovals strictly inside the Gershgorin discs),
           R = 1.00 (critical Bernoulli lemniscate), and R = 1.15 (single merged oval).
Panel (B): Polynomial root-radius envelopes for Q_beta(z) = z^4 - beta*z^3 - 1 on beta in [0, 4]:
           exact positive root r_max(beta), Cauchy bound R_C(beta) = 1 + max(beta, 1), and
           Fujiwara bound R_F(beta) = 2*max(beta, 2^(-1/4)), highlighting the exact crossover
           at beta* = 1 where R_C(1) = R_F(1) = 2.
"""
from __future__ import annotations

import mpmath as mp


def fmt_coords(pts: list[tuple[mp.mpf, mp.mpf]], digits: int = 5) -> str:
    return " ".join(f"({mp.nstr(x, digits)},{mp.nstr(y, digits)})" for x, y in pts)


def cassini_upper_half(c: mp.mpf, R: mp.mpf, n_pts: int = 45) -> list[tuple[mp.mpf, mp.mpf]]:
    """Return exact (x, y) points on the upper-right quadrant (x >= 0, y >= 0) of |z^2 - c^2| = R^2."""
    # Polar parameterization: r^4 - 2*c^2*r^2*cos(2*theta) + (c^4 - R^4) = 0
    # In Cartesian x: y^2 = sqrt(R^4 + 4*c^2*x^2) - (x^2 + c^2)
    x_max = mp.sqrt(c**2 + R**2)
    x_min = mp.sqrt(c**2 - R**2) if R < c else mp.mpf(0)
    pts: list[tuple[mp.mpf, mp.mpf]] = []
    for k in range(n_pts + 1):
        # Cosine spacing concentrates points cleanly near vertical tangents x_min, x_max
        t = mp.mpf(k) / n_pts
        x = x_min + (x_max - x_min) * (1 - mp.cos(mp.pi * t)) / 2
        y2 = mp.sqrt(R**4 + 4 * c**2 * x**2) - (x**2 + c**2)
        y = mp.sqrt(max(mp.mpf(0), y2))
        pts.append((x, y))
    return pts


def circle_upper_half(cx: mp.mpf, R: mp.mpf, n_pts: int = 36) -> list[tuple[mp.mpf, mp.mpf]]:
    pts: list[tuple[mp.mpf, mp.mpf]] = []
    for k in range(n_pts + 1):
        ang = mp.pi * k / n_pts
        pts.append((cx + R * mp.cos(ang), R * mp.sin(ang)))
    return pts


def main() -> None:
    mp.mp.dps = 35
    c = mp.mpf(1)

    print("=== PANEL A: BRAUER CASSINI OVALS (upper half, x >= 0; mirror by +-x, +-y) ===")
    for label, R_str in [("Cassini_070", "0.70"), ("Cassini_100", "1.00"), ("Cassini_115", "1.15")]:
        R = mp.mpf(R_str)
        pts = cassini_upper_half(c, R, n_pts=30)
        print(f"% {label} (right upper branch):")
        print(fmt_coords(pts, 5))

    print("% Gershgorin_070 (right upper semicircle, center +1, R=0.70):")
    print(fmt_coords(circle_upper_half(c, mp.mpf("0.70"), n_pts=30), 5))
    print(f"Inner axial reach at R=0.70: x_G = 0.30, x_C = sqrt(0.51) = {mp.nstr(mp.sqrt(mp.mpf('0.51')), 10)}")

    print("\n=== PANEL B: Q_beta(z) = z^4 - beta*z^3 - 1 ROOT RADII ON beta in [0, 4] ===")
    betas = [mp.mpf(k) / 10 for k in range(41)]
    r_exact: list[tuple[mp.mpf, mp.mpf]] = []
    r_cauchy: list[tuple[mp.mpf, mp.mpf]] = []
    r_fuji: list[tuple[mp.mpf, mp.mpf]] = []
    fuj_floor = 2 * mp.power(mp.mpf("0.5"), mp.mpf("0.25"))  # 2^(3/4) = 1.68179283...
    for b in betas:
        root = mp.findroot(lambda r: r**4 - b * r**3 - 1, max(mp.mpf(1), b + mp.mpf("0.3")))
        rc = 1 + max(b, mp.mpf(1))
        rf = max(2 * b, fuj_floor)
        assert root < rc and root <= rf
        r_exact.append((b, root))
        r_cauchy.append((b, rc))
        r_fuji.append((b, rf))

    for name, arr in [("r_exact", r_exact), ("R_Cauchy", r_cauchy), ("R_Fujiwara", r_fuji)]:
        print(f"% {name}:")
        print(fmt_coords(arr, 5))

    print("\n=== PANEL B EXACT BENCHMARKS ===")
    print(f"Fujiwara floor 2^(3/4) = {mp.nstr(fuj_floor, 15)}")
    for b_str in ("0", "0.5", "1", "2", "4"):
        b = mp.mpf(b_str)
        rt = mp.findroot(lambda r: r**4 - b * r**3 - 1, max(mp.mpf(1), b + mp.mpf("0.3")))
        rc = 1 + max(b, mp.mpf(1))
        rf = max(2 * b, fuj_floor)
        print(f"beta={b_str}: r_max={mp.nstr(rt, 10)}, R_C={mp.nstr(rc, 10)}, R_F={mp.nstr(rf, 10)}")


if __name__ == "__main__":
    main()
