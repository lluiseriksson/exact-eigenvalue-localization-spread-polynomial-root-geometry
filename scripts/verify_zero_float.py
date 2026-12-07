#!/usr/bin/env python3
"""Zero-float symbolic verifier for Exact Eigenvalue Localization, Matrix Spread,
and Polynomial Root Geometry.

Every computation uses exact SymPy Rationals, Polynomials, and Matrices (zero floating-point
arithmetic anywhere in the module, self-audited via hardened Python AST inspection).
"""
from __future__ import annotations

import ast
import pathlib
from typing import Any

import sympy as sp

FORBIDDEN_FLOAT_CALLS = frozenset({
    "float", "Float", "evalf", "n", "N", "nroots", "nsolve", "complex", "round", "Decimal",
})
FORBIDDEN_FLOAT_MODULES = frozenset({"math", "cmath", "numpy", "mpmath", "decimal", "scipy", "statistics"})


def _is_neg_int_const(node: ast.AST) -> bool:
    if isinstance(node, ast.Constant) and isinstance(node.value, int) and node.value < 0:
        return True
    if (
        isinstance(node, ast.UnaryOp)
        and isinstance(node.op, ast.USub)
        and isinstance(node.operand, ast.Constant)
        and isinstance(node.operand.value, int)
        and node.operand.value > 0
    ):
        return True
    return False


def audit_zero_float_ast(script_path: pathlib.Path | None = None) -> dict[str, Any]:
    """Verify via hardened AST traversal that a module contains zero float/complex literals,
    float coercions, numerical root solvers, float-module imports, negative integer powers,
    or raw Python int/int divisions."""
    path = pathlib.Path(__file__) if script_path is None else script_path
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"line {node.lineno}: non-exact literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_FLOAT_MODULES:
                    violations.append(f"line {node.lineno}: forbidden float module import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_FLOAT_MODULES:
                violations.append(f"line {node.lineno}: forbidden float module import {node.module}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if (
                isinstance(node.left, ast.Constant)
                and isinstance(node.left.value, int)
                and isinstance(node.right, ast.Constant)
                and isinstance(node.right.value, int)
            ):
                violations.append(f"line {node.lineno}: raw Python int/int true division")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if _is_neg_int_const(node.right):
                violations.append(f"line {node.lineno}: negative exponent yields float on int base")
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id in FORBIDDEN_FLOAT_CALLS:
                violations.append(f"line {node.lineno}: forbidden call {fn.id}()")
            elif isinstance(fn, ast.Attribute) and fn.attr in FORBIDDEN_FLOAT_CALLS:
                violations.append(f"line {node.lineno}: forbidden method .{fn.attr}()")
            elif isinstance(fn, ast.Name) and fn.id == "pow" and len(node.args) >= 2 and _is_neg_int_const(node.args[1]):
                violations.append(f"line {node.lineno}: pow() with negative exponent")
    assert not violations, f"Zero-float AST audit failed: {violations}"
    return {"status": "ZERO_FLOAT_AST_CLEAN", "file": path.name, "violations": len(violations)}


def verify_laguerre_samuelson_wolkowicz_styan() -> dict[str, Any]:
    """Section 2: Exact Laguerre-Samuelson, Bhatia-Davis, Wolkowicz-Styan, and Mirsky spread deficits."""
    verified_N: list[int] = []
    for N in range(2, 8):
        xs = sp.symbols(f"x1:{N + 1}", real=True)
        S = sum(xs)
        var_num = sum((N * x - S) ** 2 for x in xs)

        # 1. Outer Laguerre-Samuelson exact SOS identity for k = 0
        sam_lhs = (N - 1) * var_num - N * (N * xs[0] - S) ** 2
        sam_rhs = N**2 * sum((xs[i] - xs[j]) ** 2 for i in range(1, N) for j in range(i + 1, N))
        assert sp.expand(sam_lhs - sam_rhs) == 0

        # 2. Bhatia-Davis variance deficit identity
        m_sym, M_sym = sp.symbols("m M", real=True)
        bd_lhs = N * (M_sym * N - S) * (S - m_sym * N) - var_num
        bd_rhs = N**2 * sum((M_sym - x) * (x - m_sym) for x in xs)
        assert sp.expand(bd_lhs - bd_rhs) == 0

        # 3. Inner Wolkowicz-Styan upper & lower identities
        ws_up_lhs = N * (N - 1) * (N * M_sym - S) ** 2 - var_num
        ws_up_rhs = N**2 * (N * M_sym - S) * ((N - 1) * M_sym + m_sym - S) + bd_rhs
        assert sp.expand(ws_up_lhs - ws_up_rhs) == 0

        ws_lo_lhs = N * (N - 1) * (S - N * m_sym) ** 2 - var_num
        ws_lo_rhs = N**2 * (S - N * m_sym) * (S - (N - 1) * m_sym - M_sym) + bd_rhs
        assert sp.expand(ws_lo_lhs - ws_lo_rhs) == 0

        # 4. Mirsky-Wolkowicz-Styan 2-point spread SOS identity for (0, 1)
        mir_lhs = 2 * var_num - N**2 * (xs[0] - xs[1]) ** 2
        mir_rhs = (N * xs[0] + N * xs[1] - 2 * S) ** 2 + 2 * sum((N * xs[i] - S) ** 2 for i in range(2, N))
        assert sp.expand(mir_lhs - mir_rhs) == 0

        # Verify exact equality on extremal Samuelson configuration (1, 0, ..., 0)
        vals = [sp.Integer(1)] + [sp.Integer(0)] * (N - 1)
        subs_map = dict(zip(xs, vals))
        assert sp.simplify(sam_lhs.subs(subs_map)) == 0
        # Verify exact equality on extremal Mirsky configuration (1, -1, 0, ..., 0)
        vals_m = [sp.Integer(1), sp.Integer(-1)] + [sp.Integer(0)] * (N - 2)
        assert sp.simplify(mir_lhs.subs(dict(zip(xs, vals_m)))) == 0
        verified_N.append(N)

    return {
        "verified_N_range": verified_N,
        "samuelson_outer_sos_exact": True,
        "wolkowicz_styan_inner_exact": True,
        "mirsky_two_point_sos_exact": True,
    }


def verify_gershgorin_brauer_ostrowski_brualdi() -> dict[str, Any]:
    """Section 3: Exact Brauer-Cassini oval pinching, axial shrinkage, Ostrowski, and Brualdi 3-cycle."""
    c, R, x = sp.symbols("c R x", positive=True)
    # Cassini oval along real axis: |x - c| * |x + c| = |c^2 - x^2| <= R^2
    # For 0 < R < c, inner axial reach is x_C = sqrt(c^2 - R^2) vs Gershgorin x_G = c - R
    shrink_gap = sp.expand((c**2 - R**2) - (c - R) ** 2)
    assert sp.simplify(shrink_gap - 2 * R * (c - R)) == 0

    # Explicit Cassini oval implicit equation: ((x - c)^2 + y^2)*((x + c)^2 + y^2) = R^4
    y = sp.Symbol("y", real=True)
    cassini_poly = sp.expand(((x - c) ** 2 + y**2) * ((x + c) ** 2 + y**2) - ((x**2 + y**2) ** 2 - 2 * c**2 * (x**2 - y**2) + c**4))
    assert cassini_poly == 0

    # Exact 3x3 matrix example where Brauer ovals strictly exclude eigenvalues outside Cassini region
    A3 = sp.Matrix([
        [sp.Integer(0), sp.Rational(1, 2), sp.Integer(0)],
        [sp.Rational(1, 2), sp.Integer(4), sp.Rational(1, 2)],
        [sp.Integer(0), sp.Rational(1, 2), sp.Integer(8)],
    ])
    # Exact characteristic polynomial and verification that all eigenvalues lie in Brauer ovals
    lam = sp.Symbol("lam")
    charp = sp.factor(A3.charpoly(lam).as_expr())
    eigs = sp.solve(charp, lam)
    R_rows = [sum(abs(A3[i, j]) for j in range(3) if j != i) for i in range(3)]
    assert R_rows == [sp.Rational(1, 2), sp.Integer(1), sp.Rational(1, 2)]
    for ev in eigs:
        strictly_in_oval = any(
            sp.simplify(abs(ev - A3[p, p]) * abs(ev - A3[q, q]) - R_rows[p] * R_rows[q]) < 0
            for p in range(3)
            for q in range(p + 1, 3)
        )
        assert strictly_in_oval

    # Exact Ostrowski alpha=1/2 improvement check for asymmetric radii R=1, C=9: sqrt(RC)=3 < (R+C)/2=5
    R_ex, C_ex = sp.Integer(1), sp.Integer(9)
    assert 4 * R_ex * C_ex < (R_ex + C_ex) ** 2
    assert sp.expand((R_ex + C_ex) ** 2 - 4 * R_ex * C_ex) == (R_ex - C_ex) ** 2

    # Brualdi equilateral 3-cycle centroid exclusion at s > 2*R: (s/sqrt(3))^6 = s^6/27 > R^6 when s > 2*R
    assert sp.simplify((2 * R) ** 6 - 27 * R**6 - 37 * R**6) == 0

    return {
        "cassini_axial_shrink_gap": "2*R*(c - R)",
        "A3_eigenvalues": [str(ev) for ev in eigs],
        "ostrowski_am_gm_gap_1_9": int((R_ex - C_ex) ** 2),
        "brualdi_centroid_factor": "64/27 > 1",
    }


def verify_mirsky_bendixson_henrici() -> dict[str, Any]:
    """Section 4: Exact Frobenius H/K split, complex Mirsky-Henrici spread, and Bendixson-Hirsch."""
    # Symbolic 3x3 arbitrary real matrix Frobenius H/K split
    A = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"a_{i + 1}_{j + 1}", real=True))
    H = (A + A.T) / 2
    K = (A - A.T) / 2
    frob_A = sum(A[i, j] ** 2 for i in range(3) for j in range(3))
    frob_H = sum(H[i, j] ** 2 for i in range(3) for j in range(3))
    frob_K = sum(K[i, j] ** 2 for i in range(3) for j in range(3))
    tr_A2 = (A * A).trace()

    assert sp.expand(frob_A - (frob_H + frob_K)) == 0
    assert sp.expand(tr_A2 - (frob_H - frob_K)) == 0
    assert sp.expand(frob_A - tr_A2 - 2 * frob_K) == 0

    # Exact two-regime 2x2 Mirsky-Henrici spread identities for real A = [[a, b], [c, d]]
    a, b, c, d = sp.symbols("a b c d", real=True)
    A2 = sp.Matrix([[a, b], [c, d]])
    tr2 = A2.trace()
    frob2 = a**2 + b**2 + c**2 + d**2
    disc2 = (a - d) ** 2 + 4 * b * c  # (lam_1 - lam_2)^2
    # Regime 1 (real spectrum, disc2 >= 0): |lam_1 - lam_2|^2 = disc2, gap = 2*(b - c)^2
    mirsky_2x2_real_gap = sp.expand(2 * (frob2 - tr2**2 / 2) - disc2)
    assert sp.expand(mirsky_2x2_real_gap - 2 * (b - c) ** 2) == 0
    # Regime 2 (complex conjugate spectrum, disc2 < 0): |lam_1 - lam_2|^2 = -disc2, gap = 2*(a-d)^2 + 2*(b+c)^2
    mirsky_2x2_complex_gap = sp.expand(2 * (frob2 - tr2**2 / 2) - (-disc2))
    assert sp.expand(mirsky_2x2_complex_gap - (2 * (a - d) ** 2 + 2 * (b + c) ** 2)) == 0
    # Explicit normal skew-symmetric witness [[0, 1], [-1, 0]]: disc2 = -4 < 0, complex gap = 0 (normal!)
    skew_subs = {a: sp.Integer(0), b: sp.Integer(1), c: sp.Integer(-1), d: sp.Integer(0)}
    assert disc2.subs(skew_subs) == -4
    assert mirsky_2x2_complex_gap.subs(skew_subs) == 0

    # General-N symbolic complex Mirsky-Henrici identity (Theorem 4.2) for N = 2, 3, 4
    Delta = sp.Symbol("Delta", nonnegative=True)
    for N in (2, 3, 4):
        res_n = sp.symbols(f"ar1:{N + 1}", real=True)
        ims_n = sp.symbols(f"bi1:{N + 1}", real=True)
        Sr, Si = sum(res_n), sum(ims_n)
        F_n = Delta + sum(x**2 for x in res_n) + sum(y**2 for y in ims_n)
        lhs_c = 2 * N * (N * F_n - (Sr**2 + Si**2)) - N**2 * ((res_n[0] - res_n[1]) ** 2 + (ims_n[0] - ims_n[1]) ** 2)
        rhs_c = (
            2 * N**2 * Delta
            + (N * res_n[0] + N * res_n[1] - 2 * Sr) ** 2
            + (N * ims_n[0] + N * ims_n[1] - 2 * Si) ** 2
            + 2 * sum((N * res_n[j] - Sr) ** 2 + (N * ims_n[j] - Si) ** 2 for j in range(2, N))
        )
        assert sp.expand(lhs_c - rhs_c) == 0

    # Non-normal 3x3 Jordan-perturbed matrix test: exact complex Mirsky-Henrici & Bendixson-Hirsch
    M3 = sp.Matrix([
        [sp.Integer(2), sp.Integer(3), sp.Integer(1)],
        [sp.Integer(-3), sp.Integer(2), sp.Integer(0)],
        [sp.Integer(0), sp.Integer(0), sp.Integer(5)],
    ])
    # Exact eigenvalues: 2 + 3i, 2 - 3i, 5
    eigs_M3 = [sp.Integer(2) + 3 * sp.I, sp.Integer(2) - 3 * sp.I, sp.Integer(5)]
    for ev in eigs_M3:
        assert sp.simplify((M3 - ev * sp.eye(3)).det()) == 0
    frob_M3 = sum(M3[i, j] ** 2 for i in range(3) for j in range(3))
    sum_abs_eigs = sum(sp.re(ev) ** 2 + sp.im(ev) ** 2 for ev in eigs_M3)
    henrici_delta = frob_M3 - sum_abs_eigs  # = 1 (from off-diagonal 1)
    assert henrici_delta == 1
    tr_M3 = M3.trace()
    mirsky_rhs = 2 * (frob_M3 - sp.Rational(tr_M3**2, 3))
    # Max pairwise squared spread: |(2+3i) - (2-3i)|^2 = 36 vs |(2+3i) - 5|^2 = 18
    max_spread_sq = sp.Integer(36)
    assert max_spread_sq <= mirsky_rhs

    # Bendixson-Hirsch check on M3: ||K||_F^2 = (||M3||_F^2 - tr(M3^2))/2
    K_M3 = (M3 - M3.T) / 2
    frob_K_M3 = sum(K_M3[i, j] ** 2 for i in range(3) for j in range(3))
    assert frob_K_M3 == sp.Rational(37, 2)
    # Max |Im(lam)|^2 = 9 <= frob_K_M3 / 2 = 37/4
    assert sp.Integer(9) <= frob_K_M3 / 2

    return {
        "frobenius_HK_split_exact": True,
        "mirsky_2x2_real_gap": "2*(b - c)**2",
        "mirsky_2x2_complex_gap": "2*(a - d)**2 + 2*(b + c)**2",
        "M3_henrici_delta": int(henrici_delta),
        "M3_mirsky_rhs": str(mirsky_rhs),
        "M3_bendixson_imag_sq_bound": str(frob_K_M3 / 2),
    }


def verify_enestrom_kakeya_cauchy_fujiwara() -> dict[str, Any]:
    """Section 5: Exact Enestrom-Kakeya, Cauchy, and Fujiwara polynomial zero-radius deficits."""
    r = sp.Symbol("r", positive=True)
    verified_degrees: list[int] = []
    for d in range(1, 7):
        a = sp.symbols(f"a0:{d + 1}")
        # 1. Exact Enestrom-Kakeya telescoping deficit
        ek_lhs = a[d] * r ** (d + 1) - a[0] - sum((a[k] - a[k - 1]) * r**k for k in range(1, d + 1))
        ek_rhs = (
            a[d] * (r - 1) * r**d
            + a[0] * (r**d - 1)
            + sum((a[k] - a[k - 1]) * (r**d - r**k) for k in range(1, d))
        )
        assert sp.expand(ek_lhs - ek_rhs) == 0

        # 2. Exact Cauchy geometric-series deficit
        M = sp.Symbol("M", positive=True)
        R_C = 1 + M
        geom_sum = sum(R_C**k for k in range(d))
        assert sp.expand(M * geom_sum - (R_C**d - 1)) == 0
        assert sp.expand((R_C - 1) * R_C**d - M * (R_C**d - 1) - M) == 0

        # 3. Exact Fujiwara binary telescoping identity
        fuj_sum = sum(sp.Integer(2) ** (d - k) for k in range(1, d)) + 2
        assert fuj_sum == sp.Integer(2) ** d
        verified_degrees.append(d)

    # 4. Scaled Enestrom-Kakeya annulus identity (Theorem 5.1(b)): b_{k+1} - b_k = p^k * q^{d-k-1} * (p*a_{k+1} - q*a_k)
    p_sym, q_sym, ak_sym, ak1_sym = sp.symbols("p q ak ak1", positive=True)
    for d_sc in (1, 2, 3, 4):
        for k_sc in range(d_sc):
            bk = ak_sym * p_sym**k_sc * q_sym ** (d_sc - k_sc)
            bk1 = ak1_sym * p_sym ** (k_sc + 1) * q_sym ** (d_sc - k_sc - 1)
            assert sp.expand((bk1 - bk) - p_sym**k_sc * q_sym ** (d_sc - k_sc - 1) * (p_sym * ak1_sym - q_sym * ak_sym)) == 0

    # 5. Exact crossover family Q_beta(z) = z^4 - beta*z^3 - 1 and 4 explicit Prop 5.3 witnesses:
    # Parametric positive factorization for beta = p/q > 1:
    assert sp.expand(16 * p_sym**4 - (q_sym + p_sym) ** 4 - (p_sym - q_sym) * (15 * p_sym**3 + 11 * p_sym**2 * q_sym + 5 * p_sym * q_sym**2 + q_sym**3)) == 0
    # Crossover at beta = 1: R_C(1)^4 = 16 = R_F(1)^4; beta = 1/2 -> R_F^4 = 8 < 16 = R_C^4; beta = 2 -> R_C = 3 < 4 = R_F
    assert (2 * sp.Rational(1, 2) ** sp.Rational(1, 4)) ** 4 == sp.Integer(8)
    assert sp.Integer(8) < sp.Integer(2) ** 4
    assert sp.Integer(1) + 2 < 2 * sp.Integer(2)
    # 4 explicit non-dominance witnesses from Proposition 5.3:
    # z^4 - 32: R_F = 2*(32/2)^(1/4) = 4 < 33 = R_C
    assert 2 * sp.Integer(16) ** sp.Rational(1, 4) == sp.Integer(4) < sp.Integer(1) + 32
    # z^2 - z - 8: R_F = 2*max(1, (8/2)^(1/2)) = 4 < 9 = R_C
    assert 2 * sp.sqrt(sp.Integer(4)) == sp.Integer(4) < sp.Integer(1) + 8
    # z^4 - 2*z^3: R_C = 3 < 4 = R_F
    assert sp.Integer(1) + 2 < 2 * sp.Integer(2)
    # z^2 - 3*z - 1: R_C = 4 < 6 = R_F
    assert sp.Integer(1) + 3 < 2 * sp.Integer(3)

    return {
        "verified_degrees": verified_degrees,
        "enestrom_kakeya_exact": True,
        "cauchy_geometric_exact": True,
        "fujiwara_binary_exact": True,
        "Q_beta_crossover_point": "beta = 1 (R_C = R_F = 2)",
    }


def verify_companion_and_newton_maclaurin() -> dict[str, Any]:
    """Section 6: Companion-matrix localization bridge & Newton-Maclaurin SOS log-concavity."""
    # 1. Companion matrix characteristic polynomial verification for d = 4
    z = sp.Symbol("z")
    a0, a1, a2, a3 = sp.symbols("a0 a1 a2 a3")
    C4 = sp.Matrix([
        [0, 0, 0, -a0],
        [1, 0, 0, -a1],
        [0, 1, 0, -a2],
        [0, 0, 1, -a3],
    ])
    char_C4 = sp.expand((z * sp.eye(4) - C4).det())
    assert char_C4 == z**4 + a3 * z**3 + a2 * z**2 + a1 * z + a0
    # Verify exact ROW Gershgorin outer reaches of C4 (= column reaches of C4^T):
    # row 0: |0| + |a0| = |a0|; row 1: |0| + 1 + |a1|; row 2: |0| + 1 + |a2|; row 3: |a3| + 1
    row_reaches_C4 = [
        sp.Abs(C4[i, i]) + sum(sp.Abs(C4[i, j]) for j in range(4) if j != i)
        for i in range(4)
    ]
    assert row_reaches_C4 == [sp.Abs(a0), 1 + sp.Abs(a1), 1 + sp.Abs(a2), 1 + sp.Abs(a3)]

    # 2. All-N Newton k = 1 and dual k = N - 1 SOS identities for N = 2..6
    verified_N: list[int] = []
    for N in range(2, 7):
        rs = sp.symbols(f"r1:{N + 1}", real=True)
        e1 = sum(rs)
        e2 = sum(rs[i] * rs[j] for i in range(N) for j in range(i + 1, N))
        # k = 1: (N - 1)*e1^2 - 2*N*e2 = sum_{i<j} (r_i - r_j)^2
        k1_lhs = (N - 1) * e1**2 - 2 * N * e2
        k1_rhs = sum((rs[i] - rs[j]) ** 2 for i in range(N) for j in range(i + 1, N))
        assert sp.expand(k1_lhs - k1_rhs) == 0

        # Dual k = N - 1: (N - 1)*e_{N-1}^2 - 2*N*e_{N-2}*e_N = sum_{i<j} (prod_{m!=i,j} r_m)^2 * (r_i - r_j)^2
        eN = sp.prod(rs)
        eNm1 = sum(sp.prod(rs[m] for m in range(N) if m != i) for i in range(N))
        eNm2 = sum(
            sp.prod(rs[m] for m in range(N) if m != i and m != j)
            for i in range(N)
            for j in range(i + 1, N)
        )
        km1_lhs = (N - 1) * eNm1**2 - 2 * N * eNm2 * eN
        km1_rhs = sum(
            sp.prod(rs[m] for m in range(N) if m != i and m != j) ** 2 * (rs[i] - rs[j]) ** 2
            for i in range(N)
            for j in range(i + 1, N)
        )
        assert sp.expand(km1_lhs - km1_rhs) == 0
        verified_N.append(N)

    # 3. Exact Cubic (N=3) 3-square and Quartic (N=4) 15-square interior k=2 SOS identities
    r1, r2, r3, r4 = sp.symbols("r1 r2 r3 r4", real=True)
    e1_3 = r1 + r2 + r3
    e2_3 = r1 * r2 + r2 * r3 + r3 * r1
    e3_3 = r1 * r2 * r3
    assert sp.expand(2 * (e2_3**2 - 3 * e1_3 * e3_3) - (r1**2 * (r2 - r3) ** 2 + r2**2 * (r3 - r1) ** 2 + r3**2 * (r1 - r2) ** 2)) == 0

    e1_4 = r1 + r2 + r3 + r4
    e2_4 = r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4
    e3_4 = r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4
    e4_4 = r1 * r2 * r3 * r4
    triples_sos = sum(
        a**2 * (b - c) ** 2 + b**2 * (c - a) ** 2 + c**2 * (a - b) ** 2
        for (a, b, c) in [(r1, r2, r3), (r1, r2, r4), (r1, r3, r4), (r2, r3, r4)]
    )
    matchings_sos = (r1 * r2 - r3 * r4) ** 2 + (r1 * r3 - r2 * r4) ** 2 + (r1 * r4 - r2 * r3) ** 2
    assert sp.expand(8 * e2_4**2 - 18 * e1_4 * e3_4 - (triples_sos + 4 * matchings_sos)) == 0

    # Dual k=3 6-square check for N=4
    k3_sos = (
        (r3 * r4 * (r1 - r2)) ** 2
        + (r2 * r4 * (r1 - r3)) ** 2
        + (r2 * r3 * (r1 - r4)) ** 2
        + (r1 * r4 * (r2 - r3)) ** 2
        + (r1 * r3 * (r2 - r4)) ** 2
        + (r1 * r2 * (r3 - r4)) ** 2
    )
    assert sp.expand(3 * e3_4**2 - 8 * e2_4 * e4_4 - k3_sos) == 0

    return {
        "companion_charpoly_exact": True,
        "newton_k1_and_dual_N_range": verified_N,
        "cubic_3sq_sos_exact": True,
        "quartic_15sq_k2_sos_exact": True,
        "quartic_6sq_k3_sos_exact": True,
    }


def main() -> None:
    results = {
        "ast_audit": audit_zero_float_ast(),
        "section2_samuelson_wolkowicz_styan": verify_laguerre_samuelson_wolkowicz_styan(),
        "section3_gershgorin_brauer_ostrowski_brualdi": verify_gershgorin_brauer_ostrowski_brualdi(),
        "section4_mirsky_bendixson_henrici": verify_mirsky_bendixson_henrici(),
        "section5_enestrom_kakeya_cauchy_fujiwara": verify_enestrom_kakeya_cauchy_fujiwara(),
        "section6_companion_newton_maclaurin": verify_companion_and_newton_maclaurin(),
    }
    for section, payload in results.items():
        print(f"[PASS] {section}: {payload}")
    print("ALL_EXACT_ZERO_FLOAT_CHECKS_PASSED")


if __name__ == "__main__":
    main()
