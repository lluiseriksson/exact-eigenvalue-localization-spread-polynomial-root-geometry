"""Exact zero-float pytest suite for Eigenvalue Localization, Matrix Spread,
and Polynomial Root Geometry.
"""
from __future__ import annotations

import itertools
import pathlib
import sys

import sympy as sp

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.joinpath("scripts")))

import verify_zero_float as vzf  # noqa: E402


def test_zero_float_ast_audit() -> None:
    for target in (
        ROOT.joinpath("scripts", "verify_zero_float.py"),
        ROOT.joinpath("tests", "test_localization_geometry.py"),
    ):
        res = vzf.audit_zero_float_ast(target)
        assert res["status"] == "ZERO_FLOAT_AST_CLEAN"
        assert res["violations"] == 0


def test_laguerre_samuelson_wolkowicz_styan_and_grids() -> None:
    res = vzf.verify_laguerre_samuelson_wolkowicz_styan()
    assert res["samuelson_outer_sos_exact"] is True
    assert res["wolkowicz_styan_inner_exact"] is True
    assert res["mirsky_two_point_sos_exact"] is True

    # Exhaustive finite-grid verification for N = 2, 3, 4 on {-2, -1, 0, 1, 3}
    grid = [sp.Integer(-2), sp.Integer(-1), sp.Integer(0), sp.Integer(1), sp.Integer(3)]
    for N in (2, 3, 4):
        inv_N = sp.Rational(1, N)
        for tup in itertools.product(grid, repeat=N):
            S = sum(tup)
            mu = sp.Rational(S, N)
            sig2 = inv_N * sum((x - mu) ** 2 for x in tup)
            xmin, xmax = min(tup), max(tup)
            for xk in tup:
                assert (xk - mu) ** 2 <= (N - 1) * sig2
            assert sig2 <= (N - 1) * (xmax - mu) ** 2
            assert sig2 <= (N - 1) * (mu - xmin) ** 2
            assert (xmax - xmin) ** 2 <= 2 * N * sig2


def test_gershgorin_brauer_ostrowski_brualdi() -> None:
    res = vzf.verify_gershgorin_brauer_ostrowski_brualdi()
    assert res["cassini_axial_shrink_gap"] == "2*R*(c - R)"
    assert res["ostrowski_am_gm_gap_1_9"] == 64

    # Verify Cassini oval strictly beats Gershgorin union at the inner axial midpoint region
    c, R = sp.Integer(10), sp.Integer(7)
    x_G = c - R
    x_C_sq = c**2 - R**2
    assert x_C_sq - x_G**2 == 2 * R * (c - R) == 42


def test_mirsky_bendixson_henrici_exact() -> None:
    res = vzf.verify_mirsky_bendixson_henrici()
    assert res["frobenius_HK_split_exact"] is True
    assert res["mirsky_2x2_real_gap"] == "2*(b - c)**2"
    assert res["mirsky_2x2_complex_gap"] == "2*(a - d)**2 + 2*(b + c)**2"
    assert res["M3_henrici_delta"] == 1
    assert res["M3_bendixson_imag_sq_bound"] == "37/4"

    # Degenerate symmetric matrix check: ||A||_F^2 = tr(A^2), ||K||_F^2 = 0
    S3 = sp.Matrix([[1, 2, -1], [2, 3, 4], [-1, 4, 5]])
    frob_S = sum(S3[i, j] ** 2 for i in range(3) for j in range(3))
    assert frob_S == (S3 * S3).trace()


def test_enestrom_kakeya_cauchy_fujiwara() -> None:
    res = vzf.verify_enestrom_kakeya_cauchy_fujiwara()
    assert res["verified_degrees"] == [1, 2, 3, 4, 5, 6]

    # Exact zero-float algebraic annulus certificate on P(z) = 1 + 2z + 3z^2 + 5z^3:
    # Coefficient ratios: a0/a1 = 1/2, a1/a2 = 2/3, a2/a3 = 3/5 => annulus [1/2, 2/3].
    # Upper bound |z| <= 2/3 via Theorem 5.1(b) on 27 * P(2w / 3) = 27 + 36w + 36w^2 + 40w^3:
    w = sp.Symbol("w")
    P_expr = 5 * w**3 + 3 * w**2 + 2 * w + 1
    P_upper = sp.Poly(sp.expand(27 * P_expr.subs(w, sp.Rational(2, 3) * w)), w)
    b_up = list(reversed(P_upper.all_coeffs()))
    assert b_up == [27, 36, 36, 40]
    assert 0 < b_up[0] <= b_up[1] <= b_up[2] <= b_up[3]
    # Lower bound |z| >= 1/2 via reciprocal polynomial 8 * w^3 * P(1 / (2w)) = 5 + 6w + 8w^2 + 8w^3:
    P_recip = 5 + 3 * (2 * w) + 2 * (2 * w) ** 2 + 1 * (2 * w) ** 3
    P_lower = sp.Poly(sp.expand(P_recip), w)
    b_lo = list(reversed(P_lower.all_coeffs()))
    assert b_lo == [5, 6, 8, 8]
    assert 0 < b_lo[0] <= b_lo[1] <= b_lo[2] <= b_lo[3]


def test_companion_and_newton_maclaurin_mixed_signs() -> None:
    res = vzf.verify_companion_and_newton_maclaurin()
    assert res["quartic_15sq_k2_sos_exact"] is True
    assert res["quartic_6sq_k3_sos_exact"] is True

    # Verify Newton-Maclaurin on mixed-sign and zero-containing real roots (where positive-only proofs fail!)
    for roots in (
        (-5, -1, 2, 7),
        (-3, 0, 0, 4),
        (-4, -2, -1, 0),
        (1, 1, 1, 1),
    ):
        r1, r2, r3, r4 = (sp.Integer(v) for v in roots)
        e1 = r1 + r2 + r3 + r4
        e2 = r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4
        e3 = r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4
        e4 = r1 * r2 * r3 * r4
        E1 = sp.Rational(1, 4) * e1
        E2 = sp.Rational(1, 6) * e2
        E3 = sp.Rational(1, 4) * e3
        E4 = e4
        assert E1**2 >= E2
        assert E2**2 >= E1 * E3
        assert E3**2 >= E2 * E4
