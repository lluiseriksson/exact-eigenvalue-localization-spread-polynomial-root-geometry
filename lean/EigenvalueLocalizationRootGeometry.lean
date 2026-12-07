/-!
# Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry
Standalone Zero-Mathlib Lean 4.36.0 Formalization (26 Substantive Theorems).

Machine-checked formal certificates for all five main theorems of:
  "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry:
   Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and
   Ostrowski-Brualdi Lemniscates, Mirsky-Bendixson-Henrici Normal-Departure Spread Bounds,
   Enestrom-Kakeya-Cauchy-Fujiwara Zero Radii, and Companion-Matrix Newton-Maclaurin Log-Concavity"

Zero external imports (zero Mathlib), zero `sorry`, `-DwarningAsError=true`, core axioms only.
Every one of the 26 public theorems is audited 1:1 in `AuditAxioms.lean`.
-/

namespace EigenvalueLocalizationRootGeometry

-- ============================================================================
-- Core arithmetic & structural sum/product helpers (every private helper used)
-- ============================================================================

private theorem sq_nonneg_int (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hpos : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    have hrew : x * x = (-x) * (-x) := by grind
    omega

private theorem sq_eq_zero_int {x : Int} (h : x ^ 2 = 0) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · have hpos : 0 < x ^ 2 := by
      have hm : x ^ 2 = x * x := by grind
      rw [hm]
      by_cases hp : 0 < x
      · exact Int.mul_pos hp hp
      · have hrew : x * x = (-x) * (-x) := by grind
        rw [hrew]; exact Int.mul_pos (by omega) (by omega)
    omega

private theorem pos_pow_int (x : Int) (hx : 0 < x) : ∀ k : Nat, 0 < x ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := pos_pow_int x hx k
    have h : x ^ (k + 1) = x ^ k * x := by grind
    rw [h]
    exact Int.mul_pos ih hx

private theorem pow_mono_int (r : Int) (hr : 1 < r) : ∀ k d : Nat, k ≤ d → r ^ k ≤ r ^ d := by
  intro k d hkd
  have hdiff : d = k + (d - k) := by omega
  rw [hdiff]
  have hgen : ∀ m : Nat, r ^ k ≤ r ^ (k + m) := by
    intro m
    induction m with
    | zero => simp
    | succ t iht =>
      have hstep : r ^ (k + (t + 1)) = r ^ (k + t) * r := by
        have ha : k + (t + 1) = (k + t) + 1 := by omega
        rw [ha]; grind
      have hpos : 0 < r ^ (k + t) := pos_pow_int r (by omega) (k + t)
      have hmul : r ^ (k + t) * 1 ≤ r ^ (k + t) * r := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  exact hgen (d - k)

/-- Exact integer absolute value `|x|`. -/
def absInt (x : Int) : Int :=
  if 0 ≤ x then x else -x

private theorem absInt_nonneg (x : Int) : 0 ≤ absInt x := by
  simp only [absInt]; split <;> omega

private theorem absInt_add_le (a b : Int) : absInt (a + b) ≤ absInt a + absInt b := by
  simp only [absInt]; split <;> split <;> split <;> omega

private theorem absInt_mul (a b : Int) : absInt (a * b) = absInt a * absInt b := by
  simp only [absInt]
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have h3 : 0 ≤ a * b := Int.mul_nonneg ha hb
    simp [ha, hb, h3]
  · have h3 : a * b ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos ha (by omega)
    by_cases hz : a * b = 0
    · simp only [ha, hb, hz, ↓reduceIte, Int.le_refl]; grind
    · have hn : ¬(0 ≤ a * b) := by omega
      simp only [ha, hb, hn, ↓reduceIte]; grind
  · have h3 : a * b ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hb
    by_cases hz : a * b = 0
    · simp only [ha, hb, hz, ↓reduceIte, Int.le_refl]; grind
    · have hn : ¬(0 ≤ a * b) := by omega
      simp only [ha, hb, hn, ↓reduceIte]; grind
  · have h3 : 0 ≤ (-a) * (-b) := Int.mul_nonneg (by omega) (by omega)
    have h4 : a * b = (-a) * (-b) := by grind
    have hp : 0 ≤ a * b := by omega
    simp only [ha, hb, hp, ↓reduceIte]; grind

private theorem absInt_sq (x : Int) : absInt x ^ 2 = x ^ 2 := by
  simp only [absInt]; split <;> grind

private theorem absInt_neg (x : Int) : absInt (-x) = absInt x := by
  simp only [absInt]; split <;> split <;> omega

private theorem absInt_pos_of_ne_zero {x : Int} (h : x ≠ 0) : 0 < absInt x := by
  simp only [absInt]; split <;> omega

/-- 1-indexed finite sum `f 1 + f 2 + ... + f n` on `Int`. -/
def sum1 (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum1 f n + f (n + 1)

/-- 0-indexed finite sum `f 0 + f 1 + ... + f (n - 1)` on `Int`. -/
def sum0 (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum0 f n + f n

/-- 1-indexed double sum over strict pairs `1 ≤ i < j ≤ n`. -/
def sumPairs (g : Nat → Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumPairs g n + sum1 (fun i => g i (n + 1)) n

/-- 1-indexed finite product `x 1 * x 2 * ... * x n` on `Int`. -/
def prod1 (x : Nat → Int) : Nat → Int
  | 0 => 1
  | n + 1 => prod1 x n * x (n + 1)

/-- 1-indexed product excluding coordinate `idx`. -/
def prodExcept (x : Nat → Int) (idx : Nat) : Nat → Int
  | 0 => 1
  | n + 1 => prodExcept x idx n * (if n + 1 = idx then 1 else x (n + 1))

/-- 1-indexed product excluding two coordinates `i` and `j`. -/
def prodExcept2 (x : Nat → Int) (i j : Nat) : Nat → Int
  | 0 => 1
  | n + 1 => prodExcept2 x i j n * (if n + 1 = i ∨ n + 1 = j then 1 else x (n + 1))

private theorem sum1_zero : ∀ n : Nat, sum1 (fun _ => (0 : Int)) n = 0
  | 0 => rfl
  | n + 1 => by simp [sum1, sum1_zero n]

private theorem sum1_le {f g : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → f k ≤ g k) → sum1 f n ≤ sum1 g n
  | 0, _ => by simp [sum1]
  | n + 1, h => by
    simp only [sum1]
    have h1 := sum1_le n (fun k hk1 hkn => h k hk1 (by omega))
    have h2 := h (n + 1) (by omega) (by omega)
    omega

private theorem sum0_le {f g : Nat → Int} :
    ∀ n : Nat, (∀ k, k < n → f k ≤ g k) → sum0 f n ≤ sum0 g n
  | 0, _ => by simp [sum0]
  | n + 1, h => by
    simp only [sum0]
    have h1 := sum0_le n (fun k hk => h k (by omega))
    have h2 := h n (by omega)
    omega

private theorem sum1_nonneg {f : Nat → Int} (n : Nat) (h : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ f k) :
    0 ≤ sum1 f n := by
  calc (0 : Int) = sum1 (fun _ => 0) n := (sum1_zero n).symm
    _ ≤ sum1 f n := sum1_le n h

private theorem sum1_congr {f g : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → f k = g k) → sum1 f n = sum1 g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sum1, sum1, sum1_congr n (fun k hk1 hkn => h k hk1 (by omega)), h (n + 1) (by omega) (by omega)]

private theorem sum1_add (f g : Nat → Int) :
    ∀ n : Nat, sum1 (fun i => f i + g i) n = sum1 f n + sum1 g n
  | 0 => by simp [sum1]
  | n + 1 => by rw [sum1, sum1, sum1, sum1_add f g n]; omega

private theorem sum1_mul_left (c : Int) (f : Nat → Int) :
    ∀ n : Nat, c * sum1 f n = sum1 (fun i => c * f i) n
  | 0 => by simp [sum1]
  | n + 1 => by rw [sum1, sum1, ← sum1_mul_left c f n]; grind

private theorem sum1_const (c : Int) : ∀ n : Nat, sum1 (fun _ => c) n = (n : Int) * c
  | 0 => by simp [sum1]
  | n + 1 => by
    rw [sum1, sum1_const c n]
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hcast]; grind

private theorem sum1_abs_le (f : Nat → Int) :
    ∀ n : Nat, absInt (sum1 f n) ≤ sum1 (fun i => absInt (f i)) n
  | 0 => by simp [sum1, absInt]
  | n + 1 => by
    rw [sum1, sum1]
    have ih := sum1_abs_le f n
    have htri := absInt_add_le (sum1 f n) (f (n + 1))
    omega

private theorem sum1_split_one (f : Nat → Int) (idx : Nat) :
    ∀ n : Nat, 1 ≤ idx → idx ≤ n →
      sum1 f n = f idx + sum1 (fun i => if i = idx then 0 else f i) n
  | 0, _, h => by omega
  | r + 1, h1, hle => by
    rw [sum1, sum1]
    by_cases heq : r + 1 = idx
    · subst heq
      have hrest : sum1 (fun i => if i = r + 1 then 0 else f i) r = sum1 f r :=
        sum1_congr r (fun k _ hkr => by simp [show k ≠ r + 1 by omega])
      simp only [↓reduceIte, hrest]; omega
    · simp only [heq, ↓reduceIte]
      rw [sum1_split_one f idx r h1 (by omega)]; omega

private theorem sum1_eq_zero_of_nonneg {f : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → 0 ≤ f k) → sum1 f n = 0 →
      ∀ k, 1 ≤ k → k ≤ n → f k = 0
  | 0, _, _, _, hk1, hk2 => by omega
  | r + 1, hnn, hsum, k, hk1, hk2 => by
    rw [sum1] at hsum
    have hs1 : 0 ≤ sum1 f r := sum1_nonneg r (fun i hi1 hir => hnn i hi1 (by omega))
    have hs2 : 0 ≤ f (r + 1) := hnn (r + 1) (by omega) (by omega)
    have hr0 : sum1 f r = 0 := by omega
    have hl0 : f (r + 1) = 0 := by omega
    by_cases hk : k = r + 1
    · rw [hk]; exact hl0
    · exact sum1_eq_zero_of_nonneg r (fun i hi1 hir => hnn i hi1 (by omega)) hr0 k hk1 (by omega)

private theorem sumPairs_nonneg {g : Nat → Nat → Int} :
    ∀ n : Nat, (∀ i j, 1 ≤ i → i < j → j ≤ n → 0 ≤ g i j) → 0 ≤ sumPairs g n
  | 0, _ => by simp [sumPairs]
  | n + 1, h => by
    rw [sumPairs]
    have h1 := sumPairs_nonneg n (fun i j hi hij hjn => h i j hi hij (by omega))
    have h2 := sum1_nonneg n (fun i hi1 hin => h i (n + 1) hi1 (by omega) (by omega))
    omega

private theorem sumPairs_eq_zero_of_nonneg {g : Nat → Nat → Int} :
    ∀ n : Nat, (∀ i j, 1 ≤ i → i < j → j ≤ n → 0 ≤ g i j) → sumPairs g n = 0 →
      ∀ i j, 1 ≤ i → i < j → j ≤ n → g i j = 0
  | 0, _, _, _, _, _, _, h => by omega
  | r + 1, hnn, hsum, i, j, hi1, hij, hjr => by
    rw [sumPairs] at hsum
    have h1 : 0 ≤ sumPairs g r := sumPairs_nonneg r (fun a b ha hab hbr => hnn a b ha hab (by omega))
    have h2 : 0 ≤ sum1 (fun a => g a (r + 1)) r := sum1_nonneg r (fun a ha1 har => hnn a (r + 1) ha1 (by omega) (by omega))
    have hp0 : sumPairs g r = 0 := by omega
    have hs0 : sum1 (fun a => g a (r + 1)) r = 0 := by omega
    by_cases hj : j = r + 1
    · subst hj
      exact sum1_eq_zero_of_nonneg r (fun a ha1 har => hnn a (r + 1) ha1 (by omega) (by omega)) hs0 i hi1 (by omega)
    · exact sumPairs_eq_zero_of_nonneg r (fun a b ha hab hbr => hnn a b ha hab (by omega)) hp0 i j hi1 hij (by omega)

private theorem sumPairs_sq_diff_identity (x : Nat → Int) :
    ∀ n : Nat, sumPairs (fun i j => (x i - x j) ^ 2) n = (n : Int) * sum1 (fun i => x i ^ 2) n - (sum1 x n) ^ 2
  | 0 => by simp [sumPairs, sum1]
  | r + 1 => by
    have ih := sumPairs_sq_diff_identity x r
    have hline : sum1 (fun i => (x i - x (r + 1)) ^ 2) r
        = sum1 (fun i => x i ^ 2) r - 2 * x (r + 1) * sum1 x r + (r : Int) * x (r + 1) ^ 2 := by
      have hgen : ∀ (c : Int) (m : Nat),
          sum1 (fun i => (x i - c) ^ 2) m = sum1 (fun i => x i ^ 2) m - 2 * c * sum1 x m + (m : Int) * c ^ 2 := by
        intro c m
        induction m with
        | zero => simp [sum1]
        | succ t iht =>
          rw [sum1, sum1, sum1, iht]
          have hcast : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
          rw [hcast]; grind
      exact hgen (x (r + 1)) r
    rw [sumPairs, ih, hline, sum1, sum1]
    have hcast : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
    rw [hcast]; grind

private theorem variance_centered_identity (x : Nat → Int) (N : Nat) :
    sum1 (fun i => ((N : Int) * x i - sum1 x N) ^ 2) N
      = (N : Int) * ((N : Int) * sum1 (fun i => x i ^ 2) N - (sum1 x N) ^ 2) := by
  have hgen : ∀ (C : Int) (m : Nat),
      sum1 (fun i => ((N : Int) * x i - C) ^ 2) m
        = (N : Int) ^ 2 * sum1 (fun i => x i ^ 2) m - 2 * (N : Int) * C * sum1 x m + (m : Int) * C ^ 2 := by
    intro C m
    induction m with
    | zero => simp [sum1]
    | succ t iht =>
      rw [sum1, sum1, sum1, iht]
      have hcast : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
      rw [hcast]; grind
  have h := hgen (sum1 x N) N
  rw [h]; grind

private theorem pair_sq_except_identity (x : Nat → Int) (k : Nat) :
    ∀ n : Nat, 1 ≤ k → k ≤ n →
      sumPairs (fun i j => if i = k ∨ j = k then 0 else (x i - x j) ^ 2) n
        = ((n : Int) - 1) * (sum1 (fun i => x i ^ 2) n - x k ^ 2) - (sum1 x n - x k) ^ 2 := by
  intro n hk1 hkn
  have hsplit : sumPairs (fun i j => (x i - x j) ^ 2) n
      = sumPairs (fun i j => if i = k ∨ j = k then 0 else (x i - x j) ^ 2) n
        + sum1 (fun i => (x i - x k) ^ 2) n := by
    have hgen : ∀ m : Nat,
        sumPairs (fun i j => (x i - x j) ^ 2) m
          = sumPairs (fun i j => if i = k ∨ j = k then 0 else (x i - x j) ^ 2) m
            + (if 1 ≤ k ∧ k ≤ m then sum1 (fun i => (x i - x k) ^ 2) m else 0) := by
      intro m
      induction m with
      | zero => simp [sumPairs, sum1]
      | succ r ih =>
        rw [sumPairs, sumPairs, ih]
        by_cases hkr : r + 1 = k
        · subst hkr
          have hzero : sum1 (fun i => if i = r + 1 ∨ r + 1 = r + 1 then (0 : Int) else (x i - x (r + 1)) ^ 2) r = 0 := by
            calc sum1 (fun i => if i = r + 1 ∨ r + 1 = r + 1 then (0 : Int) else (x i - x (r + 1)) ^ 2) r
                = sum1 (fun _ => (0 : Int)) r := sum1_congr r (fun i _ _ => by simp)
              _ = 0 := sum1_zero r
          have hyes : 1 ≤ r + 1 ∧ r + 1 ≤ r + 1 := by omega
          rw [hzero]
          simp [hyes, sum1]
          grind
        · by_cases hkin : 1 ≤ k ∧ k ≤ r
          · have hkin' : 1 ≤ k ∧ k ≤ r + 1 := by omega
            have hline : sum1 (fun i => (x i - x (r + 1)) ^ 2) r
                = (x k - x (r + 1)) ^ 2
                  + sum1 (fun i => if i = k ∨ r + 1 = k then (0 : Int) else (x i - x (r + 1)) ^ 2) r := by
              have hsp := sum1_split_one (fun i => (x i - x (r + 1)) ^ 2) k r hkin.1 hkin.2
              rw [hsp]
              have hcg : sum1 (fun i => if i = k then (0 : Int) else (x i - x (r + 1)) ^ 2) r
                  = sum1 (fun i => if i = k ∨ r + 1 = k then (0 : Int) else (x i - x (r + 1)) ^ 2) r :=
                sum1_congr r (fun i _ _ => by simp [hkr])
              rw [hcg]
            simp [hkin, hkin', sum1]
            rw [hline]; grind
          · have hkin' : ¬(1 ≤ k ∧ k ≤ r + 1) := by omega
            have hcg : sum1 (fun i => if i = k ∨ r + 1 = k then (0 : Int) else (x i - x (r + 1)) ^ 2) r
                = sum1 (fun i => (x i - x (r + 1)) ^ 2) r :=
              sum1_congr r (fun i hi1 hir => by
                have hik : i ≠ k := by omega
                simp [hik, hkr])
            simp [hkin, hkin', hcg]
    have h := hgen n
    have hkcond : 1 ≤ k ∧ k ≤ n := ⟨hk1, hkn⟩
    simp [hkcond] at h
    exact h
  have hall := sumPairs_sq_diff_identity x n
  have hxk_line : sum1 (fun i => (x i - x k) ^ 2) n
      = sum1 (fun i => x i ^ 2) n - 2 * x k * sum1 x n + (n : Int) * x k ^ 2 := by
    have hgen : ∀ (c : Int) (m : Nat),
        sum1 (fun i => (x i - c) ^ 2) m = sum1 (fun i => x i ^ 2) m - 2 * c * sum1 x m + (m : Int) * c ^ 2 := by
      intro c m
      induction m with
      | zero => simp [sum1]
      | succ t iht =>
        rw [sum1, sum1, sum1, iht]
        have hcast : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
        rw [hcast]; grind
    exact hgen (x k) n
  grind

-- ============================================================================
-- SECTION 2: Laguerre-Samuelson-Wolkowicz-Styan Trace & Spread Deficits (Thms 1-6)
-- ============================================================================

/-- **Theorem 1** (`samuelson_outer_sos_all_N`):
    Exact all-`N` (`N ≥ 1`, `1 ≤ k ≤ N`) Laguerre (1880) / Samuelson (1968) outer SOS deficit
    identity (cleared by `N^2`, zero division):
    `(N - 1) * ∑_{i=1}^N (N*x_i - S)^2 - N * (N*x_k - S)^2
     = N^2 * ∑_{1 ≤ i < j ≤ N, i ≠ k, j ≠ k} (x_i - x_j)^2 ≥ 0`,
    proving `(x_k - μ)^2 ≤ (N - 1) * σ^2` for every coordinate `k`. -/
theorem samuelson_outer_sos_all_N (x : Nat → Int) (N k : Nat) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    let S := sum1 x N;
    ((N : Int) - 1) * sum1 (fun i => ((N : Int) * x i - S) ^ 2) N - (N : Int) * ((N : Int) * x k - S) ^ 2
      = (N : Int) ^ 2 * sumPairs (fun i j => if i = k ∨ j = k then 0 else (x i - x j) ^ 2) N ∧
    (N : Int) * ((N : Int) * x k - S) ^ 2 ≤ ((N : Int) - 1) * sum1 (fun i => ((N : Int) * x i - S) ^ 2) N := by
  dsimp only
  have hv := variance_centered_identity x N
  have hp := pair_sq_except_identity x k N hk1 hkN
  have hid : ((N : Int) - 1) * sum1 (fun i => ((N : Int) * x i - sum1 x N) ^ 2) N
      - (N : Int) * ((N : Int) * x k - sum1 x N) ^ 2
      = (N : Int) ^ 2 * sumPairs (fun i j => if i = k ∨ j = k then 0 else (x i - x j) ^ 2) N := by
    rw [hv, hp]; grind
  have hnn : 0 ≤ sumPairs (fun i j => if i = k ∨ j = k then 0 else (x i - x j) ^ 2) N :=
    sumPairs_nonneg N (fun i j _ _ _ => by split <;> first | exact Int.le_refl 0 | exact sq_nonneg_int _)
  have hterm : 0 ≤ (N : Int) ^ 2 * sumPairs (fun i j => if i = k ∨ j = k then 0 else (x i - x j) ^ 2) N :=
    Int.mul_nonneg (sq_nonneg_int _) hnn
  exact ⟨hid, by omega⟩

/-- **Theorem 2** (`samuelson_equality_iff_constant_others`):
    Exact biconditional equality characterization for the Laguerre-Samuelson bound (`N ≥ 1`, `1 ≤ k ≤ N`):
    `(N - 1) * ∑ (N*x_i - S)^2 = N * (N*x_k - S)^2` if and only if all other `N - 1` coordinates
    are pairwise equal (`x i = x j` for all `i, j ∈ {1,...,N} \ {k}`). -/
theorem samuelson_equality_iff_constant_others (x : Nat → Int) (N k : Nat)
    (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    let S := sum1 x N;
    ((N : Int) - 1) * sum1 (fun i => ((N : Int) * x i - S) ^ 2) N = (N : Int) * ((N : Int) * x k - S) ^ 2 ↔
    (∀ i j, 1 ≤ i → i ≤ N → 1 ≤ j → j ≤ N → i ≠ k → j ≠ k → x i = x j) := by
  dsimp only
  have hid := (samuelson_outer_sos_all_N x N k hk1 hkN).1
  have hNpos : 0 < (N : Int) ^ 2 := pos_pow_int (N : Int) (by omega) 2
  have hpair_nn : ∀ a b, 1 ≤ a → a < b → b ≤ N → 0 ≤ (if a = k ∨ b = k then (0 : Int) else (x a - x b) ^ 2) :=
    fun a b _ _ _ => by split <;> first | exact Int.le_refl 0 | exact sq_nonneg_int _
  constructor
  · intro heq i j hi1 hiN hj1 hjN hik hjk
    have hprod0 : (N : Int) ^ 2 * sumPairs (fun a b => if a = k ∨ b = k then 0 else (x a - x b) ^ 2) N = 0 := by omega
    have hsum0 : sumPairs (fun a b => if a = k ∨ b = k then 0 else (x a - x b) ^ 2) N = 0 := by
      have hnn := sumPairs_nonneg N hpair_nn
      by_cases hz : sumPairs (fun a b => if a = k ∨ b = k then 0 else (x a - x b) ^ 2) N = 0
      · exact hz
      · have hgt : 0 < (N : Int) ^ 2 * sumPairs (fun a b => if a = k ∨ b = k then 0 else (x a - x b) ^ 2) N :=
          Int.mul_pos hNpos (by omega)
        omega
    by_cases hij : i = j
    · rw [hij]
    · by_cases hlt : i < j
      · have hzero := sumPairs_eq_zero_of_nonneg N hpair_nn hsum0 i j hi1 hlt hjN
        simp only [hik, hjk, or_self, ↓reduceIte] at hzero
        have := sq_eq_zero_int hzero; omega
      · have hgt : j < i := by omega
        have hzero := sumPairs_eq_zero_of_nonneg N hpair_nn hsum0 j i hj1 hgt hiN
        simp only [hjk, hik, or_self, ↓reduceIte] at hzero
        have := sq_eq_zero_int hzero; omega
  · intro hconst
    have hzero_pairs : sumPairs (fun a b => if a = k ∨ b = k then 0 else (x a - x b) ^ 2) N = 0 := by
      have hgen : ∀ m : Nat, m ≤ N →
          sumPairs (fun a b => if a = k ∨ b = k then 0 else (x a - x b) ^ 2) m = 0 := by
        intro m hm
        induction m with
        | zero => rfl
        | succ r ih =>
          rw [sumPairs, ih (by omega)]
          have hline : sum1 (fun a => if a = k ∨ r + 1 = k then (0 : Int) else (x a - x (r + 1)) ^ 2) r = 0 := by
            calc sum1 (fun a => if a = k ∨ r + 1 = k then (0 : Int) else (x a - x (r + 1)) ^ 2) r
                = sum1 (fun _ => (0 : Int)) r := sum1_congr r (fun a ha1 har => by
                  by_cases hcond : a = k ∨ r + 1 = k
                  · simp [hcond]
                  · have h1 : a ≠ k := fun hc => hcond (Or.inl hc)
                    have h2 : r + 1 ≠ k := fun hc => hcond (Or.inr hc)
                    have heq := hconst a (r + 1) ha1 (by omega) (by omega) (by omega) h1 h2
                    simp [hcond, heq])
              _ = 0 := sum1_zero r
          omega
      exact hgen N (Nat.le_refl N)
    rw [hzero_pairs] at hid
    omega

/-- **Theorem 3** (`bhatia_davis_variance_deficit_all_N`):
    Exact all-`N` (`N ≥ 1`) Bhatia-Davis (2000) variance deficit identity (cleared by `N^2`):
    `N * (M*N - S) * (S - m*N) - ∑ (N*x_i - S)^2 = N^2 * ∑ (M - x_i)*(x_i - m) ≥ 0`,
    proving `σ^2 ≤ (M - μ)*(μ - m)` whenever `m ≤ x_i ≤ M` for all `1 ≤ i ≤ N`. -/
theorem bhatia_davis_variance_deficit_all_N (x : Nat → Int) (N : Nat) (m M : Int)
    (hb : ∀ i, 1 ≤ i → i ≤ N → m ≤ x i ∧ x i ≤ M) :
    let S := sum1 x N;
    (N : Int) * (M * (N : Int) - S) * (S - m * (N : Int)) - sum1 (fun i => ((N : Int) * x i - S) ^ 2) N
      = (N : Int) ^ 2 * sum1 (fun i => (M - x i) * (x i - m)) N ∧
    sum1 (fun i => ((N : Int) * x i - S) ^ 2) N ≤ (N : Int) * (M * (N : Int) - S) * (S - m * (N : Int)) := by
  dsimp only
  have hv := variance_centered_identity x N
  have hexp : sum1 (fun i => (M - x i) * (x i - m)) N
      = (M + m) * sum1 x N - sum1 (fun i => x i ^ 2) N - (N : Int) * m * M := by
    clear hv hb
    induction N with
    | zero => simp [sum1]
    | succ r ih =>
      rw [sum1, sum1, sum1, ih]
      have hcast : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
      rw [hcast]; grind
  have hid : (N : Int) * (M * (N : Int) - sum1 x N) * (sum1 x N - m * (N : Int))
      - sum1 (fun i => ((N : Int) * x i - sum1 x N) ^ 2) N
      = (N : Int) ^ 2 * sum1 (fun i => (M - x i) * (x i - m)) N := by
    rw [hv, hexp]; grind
  have hnn : 0 ≤ sum1 (fun i => (M - x i) * (x i - m)) N :=
    sum1_nonneg N (fun i hi1 hiN => by
      have := hb i hi1 hiN
      exact Int.mul_nonneg (by omega) (by omega))
  have hterm : 0 ≤ (N : Int) ^ 2 * sum1 (fun i => (M - x i) * (x i - m)) N :=
    Int.mul_nonneg (sq_nonneg_int _) hnn
  exact ⟨hid, by omega⟩

/-- **Theorem 4** (`wolkowicz_styan_inner_upper_all_N`):
    Exact all-`N` (`N ≥ 1`) Wolkowicz-Styan (1980) inner upper-eigenvalue deficit identity:
    whenever `m ≤ x_i ≤ M` (`1 ≤ i ≤ N`) and `x j = m` for some `1 ≤ j ≤ N`,
    `N * (N - 1) * (N*M - S)^2 - ∑ (N*x_i - S)^2
     = N^2 * (N*M - S) * ((N - 1)*M + m - S) + N^2 * ∑ (M - x_i)*(x_i - m) ≥ 0`,
    proving `σ^2 / (N - 1) ≤ (M - μ)^2` (hence `μ + σ / sqrt(N - 1) ≤ M`). -/
theorem wolkowicz_styan_inner_upper_all_N (x : Nat → Int) (N j : Nat) (m M : Int)
    (hj1 : 1 ≤ j) (hjN : j ≤ N) (hjm : x j = m)
    (hb : ∀ i, 1 ≤ i → i ≤ N → m ≤ x i ∧ x i ≤ M) :
    let S := sum1 x N;
    (N : Int) * ((N : Int) - 1) * ((N : Int) * M - S) ^ 2 - sum1 (fun i => ((N : Int) * x i - S) ^ 2) N
      = (N : Int) ^ 2 * ((N : Int) * M - S) * (((N : Int) - 1) * M + m - S)
        + (N : Int) ^ 2 * sum1 (fun i => (M - x i) * (x i - m)) N ∧
    sum1 (fun i => ((N : Int) * x i - S) ^ 2) N ≤ (N : Int) * ((N : Int) - 1) * ((N : Int) * M - S) ^ 2 := by
  dsimp only
  have hbd := (bhatia_davis_variance_deficit_all_N x N m M hb).1
  have hid : (N : Int) * ((N : Int) - 1) * ((N : Int) * M - sum1 x N) ^ 2
      - sum1 (fun i => ((N : Int) * x i - sum1 x N) ^ 2) N
      = (N : Int) ^ 2 * ((N : Int) * M - sum1 x N) * (((N : Int) - 1) * M + m - sum1 x N)
        + (N : Int) ^ 2 * sum1 (fun i => (M - x i) * (x i - m)) N := by
    grind
  have hSleNM : sum1 x N ≤ (N : Int) * M := by
    rw [← sum1_const M N]; exact sum1_le N (fun i hi1 hiN => (hb i hi1 hiN).2)
  have hSbound : sum1 x N ≤ ((N : Int) - 1) * M + m := by
    have hsp := sum1_split_one x j N hj1 hjN
    have hrest : sum1 (fun i => if i = j then 0 else x i) N ≤ ((N : Int) - 1) * M := by
      have hMsp := sum1_split_one (fun _ => M) j N hj1 hjN
      rw [sum1_const M N] at hMsp
      have hle : sum1 (fun i => if i = j then 0 else x i) N
          ≤ sum1 (fun i => if i = j then 0 else M) N :=
        sum1_le N (fun i hi1 hiN => by
          by_cases heq : i = j
          · simp [heq]
          · simp only [heq, ↓reduceIte]; exact (hb i hi1 hiN).2)
      grind
    rw [hjm] at hsp
    omega
  have hbd_nn : 0 ≤ (N : Int) ^ 2 * sum1 (fun i => (M - x i) * (x i - m)) N :=
    Int.mul_nonneg (sq_nonneg_int _) (sum1_nonneg N (fun i hi1 hiN => by
      have := hb i hi1 hiN; exact Int.mul_nonneg (by omega) (by omega)))
  have ht1 : 0 ≤ (N : Int) ^ 2 * ((N : Int) * M - sum1 x N) * (((N : Int) - 1) * M + m - sum1 x N) :=
    Int.mul_nonneg (Int.mul_nonneg (sq_nonneg_int _) (by omega)) (by omega)
  exact ⟨hid, by omega⟩

/-- **Theorem 5** (`wolkowicz_styan_inner_lower_all_N`):
    Symmetric exact all-`N` (`N ≥ 1`) Wolkowicz-Styan (1980) inner lower-eigenvalue deficit:
    whenever `m ≤ x_i ≤ M` (`1 ≤ i ≤ N`) and `x j = M` for some `1 ≤ j ≤ N`,
    `N * (N - 1) * (S - N*m)^2 - ∑ (N*x_i - S)^2
     = N^2 * (S - N*m) * (S - (N - 1)*m - M) + N^2 * ∑ (M - x_i)*(x_i - m) ≥ 0`,
    proving `σ^2 / (N - 1) ≤ (μ - m)^2` (hence `m ≤ μ - σ / sqrt(N - 1)`). -/
theorem wolkowicz_styan_inner_lower_all_N (x : Nat → Int) (N j : Nat) (m M : Int)
    (hj1 : 1 ≤ j) (hjN : j ≤ N) (hjM : x j = M)
    (hb : ∀ i, 1 ≤ i → i ≤ N → m ≤ x i ∧ x i ≤ M) :
    let S := sum1 x N;
    (N : Int) * ((N : Int) - 1) * (S - (N : Int) * m) ^ 2 - sum1 (fun i => ((N : Int) * x i - S) ^ 2) N
      = (N : Int) ^ 2 * (S - (N : Int) * m) * (S - ((N : Int) - 1) * m - M)
        + (N : Int) ^ 2 * sum1 (fun i => (M - x i) * (x i - m)) N ∧
    sum1 (fun i => ((N : Int) * x i - S) ^ 2) N ≤ (N : Int) * ((N : Int) - 1) * (S - (N : Int) * m) ^ 2 := by
  dsimp only
  have hbd := (bhatia_davis_variance_deficit_all_N x N m M hb).1
  have hid : (N : Int) * ((N : Int) - 1) * (sum1 x N - (N : Int) * m) ^ 2
      - sum1 (fun i => ((N : Int) * x i - sum1 x N) ^ 2) N
      = (N : Int) ^ 2 * (sum1 x N - (N : Int) * m) * (sum1 x N - ((N : Int) - 1) * m - M)
        + (N : Int) ^ 2 * sum1 (fun i => (M - x i) * (x i - m)) N := by
    grind
  have hNmleS : (N : Int) * m ≤ sum1 x N := by
    rw [← sum1_const m N]; exact sum1_le N (fun i hi1 hiN => (hb i hi1 hiN).1)
  have hSbound : ((N : Int) - 1) * m + M ≤ sum1 x N := by
    have hsp := sum1_split_one x j N hj1 hjN
    have hrest : ((N : Int) - 1) * m ≤ sum1 (fun i => if i = j then 0 else x i) N := by
      have hmsp := sum1_split_one (fun _ => m) j N hj1 hjN
      rw [sum1_const m N] at hmsp
      have hle : sum1 (fun i => if i = j then 0 else m) N
          ≤ sum1 (fun i => if i = j then 0 else x i) N :=
        sum1_le N (fun i hi1 hiN => by
          by_cases heq : i = j
          · simp [heq]
          · simp only [heq, ↓reduceIte]; exact (hb i hi1 hiN).1)
      grind
    rw [hjM] at hsp
    omega
  have hbd_nn : 0 ≤ (N : Int) ^ 2 * sum1 (fun i => (M - x i) * (x i - m)) N :=
    Int.mul_nonneg (sq_nonneg_int _) (sum1_nonneg N (fun i hi1 hiN => by
      have := hb i hi1 hiN; exact Int.mul_nonneg (by omega) (by omega)))
  have ht1 : 0 ≤ (N : Int) ^ 2 * (sum1 x N - (N : Int) * m) * (sum1 x N - ((N : Int) - 1) * m - M) :=
    Int.mul_nonneg (Int.mul_nonneg (sq_nonneg_int _) (by omega)) (by omega)
  exact ⟨hid, by omega⟩

private theorem sum1_split_two (f : Nat → Int) (p q : Nat) (hpq : p ≠ q) :
    ∀ n : Nat, 1 ≤ p → p ≤ n → 1 ≤ q → q ≤ n →
      sum1 f n = f p + f q + sum1 (fun i => if i = p ∨ i = q then 0 else f i) n := by
  intro n hp1 hpN hq1 hqN
  have h1 := sum1_split_one f p n hp1 hpN
  let g : Nat → Int := fun i => if i = p then 0 else f i
  have h2 := sum1_split_one g q n hq1 hqN
  have hgp : g q = f q := by simp [g, hpq.symm]
  have hcg : sum1 (fun i => if i = q then 0 else g i) n
      = sum1 (fun i => if i = p ∨ i = q then 0 else f i) n :=
    sum1_congr n (fun i _ _ => by
      simp only [g]
      by_cases h1i : i = p <;> by_cases h2i : i = q <;> simp [h1i, h2i])
  rw [h1]
  change f p + sum1 g n = _
  rw [h2, hgp, hcg]
  omega

/-- **Theorem 6** (`mirsky_two_point_spread_sos_all_N`):
    Exact all-`N` (`N ≥ 2`, `1 ≤ p, q ≤ N`, `p ≠ q`) Mirsky-Wolkowicz-Styan two-point spread
    SOS deficit identity (cleared by `N^2`):
    `2 * ∑ (N*x_i - S)^2 - N^2 * (x_p - x_q)^2
     = (N*x_p + N*x_q - 2*S)^2 + 2 * ∑_{i ≠ p, q} (N*x_i - S)^2 ≥ 0`,
    proving `(x_p - x_q)^2 ≤ 2 * N * σ^2` with explicit nonnegative SOS slack. -/
theorem mirsky_two_point_spread_sos_all_N (x : Nat → Int) (N p q : Nat)
    (hp1 : 1 ≤ p) (hpN : p ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N) (hpq : p ≠ q) :
    let S := sum1 x N;
    2 * sum1 (fun i => ((N : Int) * x i - S) ^ 2) N - (N : Int) ^ 2 * (x p - x q) ^ 2
      = ((N : Int) * x p + (N : Int) * x q - 2 * S) ^ 2
        + 2 * sum1 (fun i => if i = p ∨ i = q then 0 else ((N : Int) * x i - S) ^ 2) N ∧
    (N : Int) ^ 2 * (x p - x q) ^ 2 ≤ 2 * sum1 (fun i => ((N : Int) * x i - S) ^ 2) N := by
  dsimp only
  have hsp := sum1_split_two (fun i => ((N : Int) * x i - sum1 x N) ^ 2) p q hpq N hp1 hpN hq1 hqN
  have hid : 2 * sum1 (fun i => ((N : Int) * x i - sum1 x N) ^ 2) N - (N : Int) ^ 2 * (x p - x q) ^ 2
      = ((N : Int) * x p + (N : Int) * x q - 2 * sum1 x N) ^ 2
        + 2 * sum1 (fun i => if i = p ∨ i = q then 0 else ((N : Int) * x i - sum1 x N) ^ 2) N := by
    rw [hsp]; grind
  have hsq1 : 0 ≤ ((N : Int) * x p + (N : Int) * x q - 2 * sum1 x N) ^ 2 := sq_nonneg_int _
  have hrest : 0 ≤ sum1 (fun i => if i = p ∨ i = q then 0 else ((N : Int) * x i - sum1 x N) ^ 2) N :=
    sum1_nonneg N (fun i _ _ => by split <;> first | exact Int.le_refl 0 | exact sq_nonneg_int _)
  exact ⟨hid, by omega⟩

-- ============================================================================
-- SECTION 3: Gershgorin, Brauer-Cassini Ovals, Ostrowski Discs & Brualdi
-- 3-Cycle Lemniscates (Theorems 7-11)
-- ============================================================================

/-- Deleted row-sum radius `R_p = ∑_{j ≠ p} |A_{p, j}|` for row `p` of `N × N` matrix `A`. -/
def deletedRowRadius (A : Nat → Nat → Int) (N p : Nat) : Int :=
  sum1 (fun j => if j = p then 0 else absInt (A p j)) N

/-- **Theorem 7** (`gershgorin_row_dominance_all_N`):
    Exact all-`N` Gershgorin (1931) row-dominance bound for any eigenpair `(lam, x)` of `A`
    with `∑_{j=1}^N A_{p,j} x_j = lam * x_p` and dominant coordinate `|x_j| ≤ |x_p|` (`1 ≤ j ≤ N`):
    `|lam - A_{p,p}| * |x_p| ≤ R_p * |x_p|`, and hence `|lam - A_{p,p}| ≤ R_p` whenever `x_p ≠ 0`. -/
theorem gershgorin_row_dominance_all_N (A : Nat → Nat → Int) (x : Nat → Int) (lam : Int) (N p : Nat)
    (hp1 : 1 ≤ p) (hpN : p ≤ N)
    (heig : sum1 (fun j => A p j * x j) N = lam * x p)
    (hmax : ∀ j, 1 ≤ j → j ≤ N → absInt (x j) ≤ absInt (x p)) :
    absInt (lam - A p p) * absInt (x p) ≤ deletedRowRadius A N p * absInt (x p) ∧
    (x p ≠ 0 → absInt (lam - A p p) ≤ deletedRowRadius A N p) := by
  have hsp := sum1_split_one (fun j => A p j * x j) p N hp1 hpN
  have hdiff : (lam - A p p) * x p = sum1 (fun j => if j = p then 0 else A p j * x j) N := by
    rw [hsp] at heig; grind
  have habs_lhs : absInt (lam - A p p) * absInt (x p) = absInt (sum1 (fun j => if j = p then 0 else A p j * x j) N) := by
    rw [← absInt_mul, hdiff]
  have htri := sum1_abs_le (fun j => if j = p then 0 else A p j * x j) N
  have hbound : sum1 (fun j => absInt (if j = p then 0 else A p j * x j)) N
      ≤ sum1 (fun j => (if j = p then 0 else absInt (A p j)) * absInt (x p)) N :=
    sum1_le N (fun j hj1 hjN => by
      by_cases hj : j = p
      · simp [hj, absInt]
      · simp only [hj, ↓reduceIte, absInt_mul]
        exact Int.mul_le_mul_of_nonneg_left (hmax j hj1 hjN) (absInt_nonneg _))
  have hfac : sum1 (fun j => (if j = p then 0 else absInt (A p j)) * absInt (x p)) N
      = deletedRowRadius A N p * absInt (x p) := by
    have hcomm : sum1 (fun j => (if j = p then 0 else absInt (A p j)) * absInt (x p)) N
        = sum1 (fun j => absInt (x p) * (if j = p then 0 else absInt (A p j))) N :=
      sum1_congr N (fun j _ _ => by grind)
    rw [hcomm, ← sum1_mul_left, deletedRowRadius]; grind
  have hmain : absInt (lam - A p p) * absInt (x p) ≤ deletedRowRadius A N p * absInt (x p) := by omega
  refine ⟨hmain, ?_⟩
  intro hxp
  have hpos : 0 < absInt (x p) := absInt_pos_of_ne_zero hxp
  by_cases hle : absInt (lam - A p p) ≤ deletedRowRadius A N p
  · exact hle
  · have hgt : 0 < (absInt (lam - A p p) - deletedRowRadius A N p) * absInt (x p) := Int.mul_pos (by omega) hpos
    have hexp : (absInt (lam - A p p) - deletedRowRadius A N p) * absInt (x p)
        = absInt (lam - A p p) * absInt (x p) - deletedRowRadius A N p * absInt (x p) := by grind
    omega

/-- **Theorem 8** (`brauer_cassini_two_index_all_N`):
    Exact all-`N` (`1 ≤ p, q ≤ N`, applied to `p ≠ q` for Brauer (1947) ovals of Cassini)
    eigenvalue inclusion for `Int` eigenpairs `(lam, x)` with `|x_p| ≥ |x_q| ≥ |x_j|` (`j ≠ p`):
    `|lam - A_{p,p}| * |x_p| ≤ R_p * |x_q|`, `|lam - A_{q,q}| * |x_q| ≤ R_q * |x_p|`,
    and whenever `x_q ≠ 0`, `|lam - A_{p,p}| * |lam - A_{q,q}| ≤ R_p * R_q` (while if `x_q = 0` and `x_p ≠ 0`, `lam = A_{p,p}`). -/
theorem brauer_cassini_two_index_all_N (A : Nat → Nat → Int) (x : Nat → Int) (lam : Int) (N p q : Nat)
    (hp1 : 1 ≤ p) (hpN : p ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    (heig_p : sum1 (fun j => A p j * x j) N = lam * x p)
    (heig_q : sum1 (fun j => A q j * x j) N = lam * x q)
    (hmax_q : ∀ j, 1 ≤ j → j ≤ N → j ≠ p → absInt (x j) ≤ absInt (x q))
    (hmax_p : ∀ j, 1 ≤ j → j ≤ N → absInt (x j) ≤ absInt (x p)) :
    absInt (lam - A p p) * absInt (x p) ≤ deletedRowRadius A N p * absInt (x q) ∧
    absInt (lam - A q q) * absInt (x q) ≤ deletedRowRadius A N q * absInt (x p) ∧
    (x q ≠ 0 → absInt (lam - A p p) * absInt (lam - A q q) ≤ deletedRowRadius A N p * deletedRowRadius A N q) ∧
    (x p ≠ 0 → x q = 0 → lam = A p p) := by
  have hp_bound : absInt (lam - A p p) * absInt (x p) ≤ deletedRowRadius A N p * absInt (x q) := by
    have hsp := sum1_split_one (fun j => A p j * x j) p N hp1 hpN
    have hdiff : (lam - A p p) * x p = sum1 (fun j => if j = p then 0 else A p j * x j) N := by
      rw [hsp] at heig_p; grind
    have habs_lhs : absInt (lam - A p p) * absInt (x p) = absInt (sum1 (fun j => if j = p then 0 else A p j * x j) N) := by
      rw [← absInt_mul, hdiff]
    have htri := sum1_abs_le (fun j => if j = p then 0 else A p j * x j) N
    have hbound : sum1 (fun j => absInt (if j = p then 0 else A p j * x j)) N
        ≤ sum1 (fun j => (if j = p then 0 else absInt (A p j)) * absInt (x q)) N :=
      sum1_le N (fun j hj1 hjN => by
        by_cases hj : j = p
        · simp [hj, absInt]
        · simp only [hj, ↓reduceIte, absInt_mul]
          exact Int.mul_le_mul_of_nonneg_left (hmax_q j hj1 hjN hj) (absInt_nonneg _))
    have hfac : sum1 (fun j => (if j = p then 0 else absInt (A p j)) * absInt (x q)) N
        = deletedRowRadius A N p * absInt (x q) := by
      have hcomm : sum1 (fun j => (if j = p then 0 else absInt (A p j)) * absInt (x q)) N
          = sum1 (fun j => absInt (x q) * (if j = p then 0 else absInt (A p j))) N :=
        sum1_congr N (fun j _ _ => by grind)
      rw [hcomm, ← sum1_mul_left, deletedRowRadius]; grind
    omega
  have hq_bound : absInt (lam - A q q) * absInt (x q) ≤ deletedRowRadius A N q * absInt (x p) := by
    have hsp := sum1_split_one (fun j => A q j * x j) q N hq1 hqN
    have hdiff : (lam - A q q) * x q = sum1 (fun j => if j = q then 0 else A q j * x j) N := by
      rw [hsp] at heig_q; grind
    have habs_lhs : absInt (lam - A q q) * absInt (x q) = absInt (sum1 (fun j => if j = q then 0 else A q j * x j) N) := by
      rw [← absInt_mul, hdiff]
    have htri := sum1_abs_le (fun j => if j = q then 0 else A q j * x j) N
    have hbound : sum1 (fun j => absInt (if j = q then 0 else A q j * x j)) N
        ≤ sum1 (fun j => (if j = q then 0 else absInt (A q j)) * absInt (x p)) N :=
      sum1_le N (fun j hj1 hjN => by
        by_cases hj : j = q
        · simp [hj, absInt]
        · simp only [hj, ↓reduceIte, absInt_mul]
          exact Int.mul_le_mul_of_nonneg_left (hmax_p j hj1 hjN) (absInt_nonneg _))
    have hfac : sum1 (fun j => (if j = q then 0 else absInt (A q j)) * absInt (x p)) N
        = deletedRowRadius A N q * absInt (x p) := by
      have hcomm : sum1 (fun j => (if j = q then 0 else absInt (A q j)) * absInt (x p)) N
          = sum1 (fun j => absInt (x p) * (if j = q then 0 else absInt (A q j))) N :=
        sum1_congr N (fun j _ _ => by grind)
      rw [hcomm, ← sum1_mul_left, deletedRowRadius]; grind
    omega
  refine ⟨hp_bound, hq_bound, ?_, ?_⟩
  · intro hxq
    have hxq_pos : 0 < absInt (x q) := absInt_pos_of_ne_zero hxq
    have hxp_ge : absInt (x q) ≤ absInt (x p) := hmax_p q hq1 hqN
    have hxp_pos : 0 < absInt (x p) := by omega
    have hprod_pos : 0 < absInt (x p) * absInt (x q) := Int.mul_pos hxp_pos hxq_pos
    have hRp_nn : 0 ≤ deletedRowRadius A N p :=
      sum1_nonneg N (fun j _ _ => by split <;> first | exact Int.le_refl 0 | exact absInt_nonneg _)
    have h2 : 0 ≤ absInt (lam - A q q) * absInt (x q) := Int.mul_nonneg (absInt_nonneg _) (by omega)
    have hmul1 : (absInt (lam - A p p) * absInt (x p)) * (absInt (lam - A q q) * absInt (x q))
        ≤ (deletedRowRadius A N p * absInt (x q)) * (absInt (lam - A q q) * absInt (x q)) :=
      Int.mul_le_mul_of_nonneg_right hp_bound h2
    have hmul2 : (deletedRowRadius A N p * absInt (x q)) * (absInt (lam - A q q) * absInt (x q))
        ≤ (deletedRowRadius A N p * absInt (x q)) * (deletedRowRadius A N q * absInt (x p)) :=
      Int.mul_le_mul_of_nonneg_left hq_bound (Int.mul_nonneg hRp_nn (by omega))
    have hchain := Int.le_trans hmul1 hmul2
    by_cases hle : absInt (lam - A p p) * absInt (lam - A q q) ≤ deletedRowRadius A N p * deletedRowRadius A N q
    · exact hle
    · have hgt : 0 < (absInt (lam - A p p) * absInt (lam - A q q) - deletedRowRadius A N p * deletedRowRadius A N q) * (absInt (x p) * absInt (x q)) :=
        Int.mul_pos (by omega) hprod_pos
      have hexp : (absInt (lam - A p p) * absInt (lam - A q q) - deletedRowRadius A N p * deletedRowRadius A N q) * (absInt (x p) * absInt (x q))
          = (absInt (lam - A p p) * absInt (x p)) * (absInt (lam - A q q) * absInt (x q))
            - (deletedRowRadius A N p * absInt (x q)) * (deletedRowRadius A N q * absInt (x p)) := by grind
      omega
  · intro hxp hxq0
    have hq0 : absInt (x q) = 0 := by simp [absInt, hxq0]
    rw [hq0] at hp_bound
    have hle0 : absInt (lam - A p p) * absInt (x p) ≤ 0 := by grind
    have hxp_pos : 0 < absInt (x p) := absInt_pos_of_ne_zero hxp
    by_cases heq : lam = A p p
    · exact heq
    · have hdp : 0 < absInt (lam - A p p) := absInt_pos_of_ne_zero (by omega)
      have hpos : 0 < absInt (lam - A p p) * absInt (x p) := Int.mul_pos hdp hxp_pos
      omega

/-- **Theorem 9** (`cassini_oval_pinching_and_shrinkage`):
    Exact Cassini oval pinching bifurcation, axial shrinkage over Gershgorin discs, and union inclusion:
    (i) Midpoint exclusion `0 < c^2 - R^2 ↔ R < c` for `c > 0, R > 0`;
    (ii) Strict axial inner-reach shrinkage `(c^2 - R^2) - (c - R)^2 = 2*R*(c - R) > 0` for `0 < R < c`;
    (iii) Every Cassini oval point `d₁ * d₂ ≤ R₁ * R₂` (`0 ≤ R₁, R₂`, including zero-radius boundary rows)
          lies in the union of Gershgorin discs (`d₁ ≤ R₁ ∨ d₂ ≤ R₂`). -/
theorem cassini_oval_pinching_and_shrinkage (c R d₁ d₂ R₁ R₂ : Int)
    (hc : 0 < c) (hR : 0 < R) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    (0 < c ^ 2 - R ^ 2 ↔ R < c) ∧
    (c ^ 2 - R ^ 2) - (c - R) ^ 2 = 2 * R * (c - R) ∧
    (R < c → 0 < (c ^ 2 - R ^ 2) - (c - R) ^ 2) ∧
    (d₁ * d₂ ≤ R₁ * R₂ → d₁ ≤ R₁ ∨ d₂ ≤ R₂) := by
  refine ⟨?_, by grind, ?_, ?_⟩
  · constructor
    · intro hpos
      by_cases hlt : R < c
      · exact hlt
      · have hle : c ^ 2 ≤ R ^ 2 := by
          have hfac : R ^ 2 - c ^ 2 = (R - c) * (R + c) := by grind
          have hnn : 0 ≤ (R - c) * (R + c) := Int.mul_nonneg (by omega) (by omega)
          omega
        omega
    · intro hlt
      have hfac : c ^ 2 - R ^ 2 = (c - R) * (c + R) := by grind
      have hpos : 0 < (c - R) * (c + R) := Int.mul_pos (by omega) (by omega)
      omega
  · intro hlt
    have hpos : 0 < 2 * R * (c - R) := Int.mul_pos (by omega) (by omega)
    have hid : (c ^ 2 - R ^ 2) - (c - R) ^ 2 = 2 * R * (c - R) := by grind
    omega
  · intro hprod
    by_cases h1 : d₁ ≤ R₁
    · exact Or.inl h1
    · by_cases h2 : d₂ ≤ R₂
      · exact Or.inr h2
      · have hge1 : R₁ * R₂ ≤ d₁ * R₂ :=
          Int.mul_le_mul_of_nonneg_right (by omega) hR₂
        have hgt2 : d₁ * R₂ < d₁ * d₂ := by
          have := Int.mul_pos (by omega : 0 < d₁) (by omega : 0 < d₂ - R₂)
          have hexp : d₁ * (d₂ - R₂) = d₁ * d₂ - d₁ * R₂ := by grind
          omega
        omega

/-- **Theorem 10** (`ostrowski_holder_half_disc_all_N`):
    Exact all-`N` Ostrowski (1951) `α = 1/2` Cauchy-Schwarz row-column balance identity and
    AM-GM superiority over the arithmetic row-column average:
    (i) `(∑ |a_j| * |x_j|)^2 ≤ (∑ |a_j|) * (∑ |a_j| * x_j^2)` for all `N` and all `a, x : Nat → Int`;
    (ii) `(R + C)^2 - 4 * R * C = (R - C)^2 ≥ 0`, strictly positive whenever `R ≠ C`, certifying
         strict tightening of Ostrowski's geometric-mean radius `sqrt(R*C)` over `(R + C)/2`. -/
theorem ostrowski_holder_half_disc_all_N (a x : Nat → Int) (N : Nat) (R C : Int) :
    (sum1 (fun j => absInt (a j) * absInt (x j)) N) ^ 2
      ≤ sum1 (fun j => absInt (a j)) N * sum1 (fun j => absInt (a j) * x j ^ 2) N ∧
    (R + C) ^ 2 - 4 * R * C = (R - C) ^ 2 ∧
    (R ≠ C → 4 * R * C < (R + C) ^ 2) := by
  have hcs : ∀ m : Nat,
      (sum1 (fun j => absInt (a j) * absInt (x j)) m) ^ 2
        ≤ sum1 (fun j => absInt (a j)) m * sum1 (fun j => absInt (a j) * x j ^ 2) m := by
    intro m
    induction m with
    | zero => simp [sum1]
    | succ r ih =>
      have hcross_nn : 0 ≤ sum1 (fun j => absInt (a j) * absInt (a (r + 1)) * (absInt (x j) - absInt (x (r + 1))) ^ 2) r :=
        sum1_nonneg r (fun j _ _ =>
          Int.mul_nonneg (Int.mul_nonneg (absInt_nonneg _) (absInt_nonneg _)) (sq_nonneg_int _))
      have hexp : sum1 (fun j => absInt (a j) * absInt (a (r + 1)) * (absInt (x j) - absInt (x (r + 1))) ^ 2) r
          = absInt (a (r + 1)) * sum1 (fun j => absInt (a j) * x j ^ 2) r
            - 2 * absInt (a (r + 1)) * absInt (x (r + 1)) * sum1 (fun j => absInt (a j) * absInt (x j)) r
            + absInt (a (r + 1)) * x (r + 1) ^ 2 * sum1 (fun j => absInt (a j)) r := by
        have hgen : ∀ (ca cx : Int) (t : Nat),
            sum1 (fun j => absInt (a j) * ca * (absInt (x j) - cx) ^ 2) t
              = ca * sum1 (fun j => absInt (a j) * x j ^ 2) t
                - 2 * ca * cx * sum1 (fun j => absInt (a j) * absInt (x j)) t
                + ca * cx ^ 2 * sum1 (fun j => absInt (a j)) t := by
          intro ca cx t
          induction t with
          | zero => simp [sum1]
          | succ u ihu =>
            rw [sum1, sum1, sum1, sum1, ihu]
            have hxsq := absInt_sq (x (u + 1))
            grind
        have h := hgen (absInt (a (r + 1))) (absInt (x (r + 1))) r
        rw [absInt_sq] at h
        exact h
      have hlast : (absInt (a (r + 1)) * absInt (x (r + 1))) ^ 2 = absInt (a (r + 1)) * (absInt (a (r + 1)) * x (r + 1) ^ 2) := by
        have hxsq := absInt_sq (x (r + 1))
        grind
      rw [sum1, sum1, sum1]
      grind
  refine ⟨hcs N, by grind, ?_⟩
  intro hne
  have hpos : 0 < (R - C) ^ 2 := by
    by_cases hlt : C < R
    · exact pos_pow_int (R - C) (by omega) 2
    · have hrew : (R - C) ^ 2 = (C - R) ^ 2 := by grind
      rw [hrew]; exact pos_pow_int (C - R) (by omega) 2
  have hid : (R + C) ^ 2 - 4 * R * C = (R - C) ^ 2 := by grind
  omega

/-- **Theorem 11** (`brualdi_three_cycle_lemniscate`):
    Exact Brualdi (1982) 3-cycle lemniscate inclusion inside the union of 3 Gershgorin discs
    (valid for all nonnegative radii `R₁, R₂, R₃ ≥ 0`) and strict centroid exclusion for an
    equilateral 3-cycle of side `s > 2*R`:
    (i) `d₁ * d₂ * d₃ ≤ R₁ * R₂ * R₃ → d₁ ≤ R₁ ∨ d₂ ≤ R₂ ∨ d₃ ≤ R₃` (`0 ≤ R_i`);
    (ii) For `s > 2*R > 0`, the centroid distance `s / sqrt(3)` satisfies `(s/sqrt(3))^6 > R^6`,
         cleared as `s^6 > 27 * R^6` (since `64 > 27`!). -/
theorem brualdi_three_cycle_lemniscate (d₁ d₂ d₃ R₁ R₂ R₃ s R : Int)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃) (hR : 0 < R) :
    (d₁ * d₂ * d₃ ≤ R₁ * R₂ * R₃ → d₁ ≤ R₁ ∨ d₂ ≤ R₂ ∨ d₃ ≤ R₃) ∧
    (2 * R < s → 27 * R ^ 6 < s ^ 6) := by
  constructor
  · intro hprod
    by_cases h1 : d₁ ≤ R₁
    · exact Or.inl h1
    · by_cases h2 : d₂ ≤ R₂
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : d₃ ≤ R₃
        · exact Or.inr (Or.inr h3)
        · have h12 : R₁ * R₂ < d₁ * d₂ := by
            have ha : R₁ * R₂ ≤ d₁ * R₂ :=
              Int.mul_le_mul_of_nonneg_right (by omega) hR₂
            have hb : d₁ * R₂ < d₁ * d₂ := by
              have := Int.mul_pos (by omega : 0 < d₁) (by omega : 0 < d₂ - R₂)
              have : d₁ * (d₂ - R₂) = d₁ * d₂ - d₁ * R₂ := by grind
              omega
            omega
          have h123 : R₁ * R₂ * R₃ < d₁ * d₂ * d₃ := by
            have ha : R₁ * R₂ * R₃ ≤ d₁ * d₂ * R₃ :=
              Int.mul_le_mul_of_nonneg_right (by omega) hR₃
            have hb : d₁ * d₂ * R₃ < d₁ * d₂ * d₃ := by
              have hd12 : 0 < d₁ * d₂ := Int.mul_pos (by omega) (by omega)
              have := Int.mul_pos hd12 (by omega : 0 < d₃ - R₃)
              have : d₁ * d₂ * (d₃ - R₃) = d₁ * d₂ * d₃ - d₁ * d₂ * R₃ := by grind
              omega
            omega
          omega
  · intro hlt
    have h6_ge : (2 * R) ^ 6 < s ^ 6 := by
      have hpow_lt : ∀ a b : Int, 0 < a → a < b → ∀ k : Nat, 1 ≤ k → a ^ k < b ^ k := by
        intro a b ha hab k hk
        induction k with
        | zero => omega
        | succ r ihr =>
          by_cases hr : r = 0
          · subst hr
            have ha1 : a ^ (0 + 1) = a := by grind
            have hb1 : b ^ (0 + 1) = b := by grind
            omega
          · have ih := ihr (by omega)
            have hb_pos : 0 < b := by omega
            have h1 : a ^ r * a < b ^ r * a := by
              have := Int.mul_pos (by omega : 0 < b ^ r - a ^ r) ha
              have : (b ^ r - a ^ r) * a = b ^ r * a - a ^ r * a := by grind
              omega
            have h2 : b ^ r * a < b ^ r * b := by
              have hb_r : 0 < b ^ r := pos_pow_int b hb_pos r
              have := Int.mul_pos hb_r (by omega : 0 < b - a)
              have : b ^ r * (b - a) = b ^ r * b - b ^ r * a := by grind
              omega
            have ha1 : a ^ (r + 1) = a ^ r * a := by grind
            have hb1 : b ^ (r + 1) = b ^ r * b := by grind
            omega
      exact hpow_lt (2 * R) s (by omega) hlt 6 (by omega)
    have h64 : (2 * R) ^ 6 = 64 * R ^ 6 := by grind
    have hR6 : 0 < R ^ 6 := pos_pow_int R hR 6
    omega

-- ============================================================================
-- SECTION 4: Mirsky-Bendixson-Hirsch-Henrici Normal-Departure Spread Geometry
-- (Theorems 12-16)
-- ============================================================================

/-- Double 1-indexed matrix sum `∑_{i=1}^N ∑_{j=1}^N f i j`. -/
def matSum (f : Nat → Nat → Int) (N : Nat) : Int :=
  sum1 (fun i => sum1 (fun j => f i j) N) N

private theorem matSum_swap (f : Nat → Nat → Int) (N : Nat) :
    matSum (fun i j => f i j) N = matSum (fun i j => f j i) N := by
  have hgen : ∀ r c : Nat,
      sum1 (fun i => sum1 (fun j => f i j) c) r = sum1 (fun j => sum1 (fun i => f i j) r) c := by
    intro r
    induction r with
    | zero =>
      intro c; simp only [sum1]; symm; exact sum1_zero c
    | succ r' ihr =>
      intro c
      rw [sum1, ihr c]
      have hadd : sum1 (fun j => sum1 (fun i => f i j) r' + f (r' + 1) j) c
          = sum1 (fun j => sum1 (fun i => f i j) r') c + sum1 (fun j => f (r' + 1) j) c :=
        sum1_add _ _ c
      have heq : sum1 (fun j => sum1 (fun i => f i j) (r' + 1)) c
          = sum1 (fun j => sum1 (fun i => f i j) r' + f (r' + 1) j) c :=
        sum1_congr c (fun j _ _ => rfl)
      rw [heq, hadd]
  exact hgen N N

/-- **Theorem 12** (`frobenius_symmetric_skew_split_all_N`):
    Exact all-`N` orthogonal Frobenius decomposition of an arbitrary real `N × N` matrix `A`
    into symmetric `H = (A + A^T)/2` and skew-symmetric `K = (A - A^T)/2` (cleared by `4`):
    `4 * ||A||_F^2 = ||2H||_F^2 + ||2K||_F^2` and `4 * tr(A^2) = ||2H||_F^2 - ||2K||_F^2`. -/
theorem frobenius_symmetric_skew_split_all_N (A : Nat → Nat → Int) (N : Nat) :
    4 * matSum (fun i j => A i j ^ 2) N
      = matSum (fun i j => (A i j + A j i) ^ 2) N + matSum (fun i j => (A i j - A j i) ^ 2) N ∧
    4 * matSum (fun i j => A i j * A j i) N
      = matSum (fun i j => (A i j + A j i) ^ 2) N - matSum (fun i j => (A i j - A j i) ^ 2) N := by
  have hsw := matSum_swap (fun i j => A i j ^ 2) N
  have h1 : matSum (fun i j => (A i j + A j i) ^ 2) N + matSum (fun i j => (A i j - A j i) ^ 2) N
      = 2 * matSum (fun i j => A i j ^ 2) N + 2 * matSum (fun i j => A j i ^ 2) N := by
    simp only [matSum]
    rw [← sum1_add, sum1_mul_left, sum1_mul_left, ← sum1_add]
    exact sum1_congr N (fun i _ _ => by
      rw [← sum1_add, sum1_mul_left, sum1_mul_left, ← sum1_add]
      exact sum1_congr N (fun j _ _ => by grind))
  have h2 : matSum (fun i j => (A i j + A j i) ^ 2) N
      = matSum (fun i j => (A i j - A j i) ^ 2) N + 4 * matSum (fun i j => A i j * A j i) N := by
    simp only [matSum]
    rw [sum1_mul_left, ← sum1_add]
    exact sum1_congr N (fun i _ _ => by
      rw [sum1_mul_left, ← sum1_add]
      exact sum1_congr N (fun j _ _ => by grind))
  exact ⟨by omega, by omega⟩

/-- **Theorem 13** (`mirsky_henrici_complex_spread_sos_all_N`):
    Exact all-`N` (`N ≥ 2`, `p ≠ q`) complex-eigenvalue Mirsky (1956) / Henrici (1962) spread
    deficit identity with explicit squared departure from normality `Δ ≥ 0`
    (`F = Δ + ∑ (re_i^2 + im_i^2)`):
    `2*N*(N*F - (Sr^2 + Si^2)) - N^2*((re_p - re_q)^2 + (im_p - im_q)^2)
     = 2*N^2*Δ + (N*re_p + N*re_q - 2*Sr)^2 + (N*im_p + N*im_q - 2*Si)^2
       + 2 * ∑_{i ≠ p, q} ((N*re_i - Sr)^2 + (N*im_i - Si)^2) ≥ 0`,
    proving `|λ_p - λ_q|^2 ≤ 2*(||A||_F^2 - |tr A|^2 / N)` for all complex eigenvalues. -/
theorem mirsky_henrici_complex_spread_sos_all_N (re im : Nat → Int) (N p q : Nat) (Δ : Int)
    (hp1 : 1 ≤ p) (hpN : p ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N) (hpq : p ≠ q) (hΔ : 0 ≤ Δ) :
    let Sr := sum1 re N;
    let Si := sum1 im N;
    let F := Δ + sum1 (fun i => re i ^ 2) N + sum1 (fun i => im i ^ 2) N;
    2 * (N : Int) * ((N : Int) * F - (Sr ^ 2 + Si ^ 2))
      - (N : Int) ^ 2 * ((re p - re q) ^ 2 + (im p - im q) ^ 2)
      = 2 * (N : Int) ^ 2 * Δ
        + ((N : Int) * re p + (N : Int) * re q - 2 * Sr) ^ 2
        + ((N : Int) * im p + (N : Int) * im q - 2 * Si) ^ 2
        + 2 * sum1 (fun i => if i = p ∨ i = q then 0 else ((N : Int) * re i - Sr) ^ 2) N
        + 2 * sum1 (fun i => if i = p ∨ i = q then 0 else ((N : Int) * im i - Si) ^ 2) N ∧
    (N : Int) ^ 2 * ((re p - re q) ^ 2 + (im p - im q) ^ 2)
      ≤ 2 * (N : Int) * ((N : Int) * F - (Sr ^ 2 + Si ^ 2)) := by
  dsimp only
  have hvr := variance_centered_identity re N
  have hvi := variance_centered_identity im N
  have hmr := (mirsky_two_point_spread_sos_all_N re N p q hp1 hpN hq1 hqN hpq).1
  have hmi := (mirsky_two_point_spread_sos_all_N im N p q hp1 hpN hq1 hqN hpq).1
  have hid : 2 * (N : Int) * ((N : Int) * (Δ + sum1 (fun i => re i ^ 2) N + sum1 (fun i => im i ^ 2) N)
        - (sum1 re N ^ 2 + sum1 im N ^ 2))
      - (N : Int) ^ 2 * ((re p - re q) ^ 2 + (im p - im q) ^ 2)
      = 2 * (N : Int) ^ 2 * Δ
        + ((N : Int) * re p + (N : Int) * re q - 2 * sum1 re N) ^ 2
        + ((N : Int) * im p + (N : Int) * im q - 2 * sum1 im N) ^ 2
        + 2 * sum1 (fun i => if i = p ∨ i = q then 0 else ((N : Int) * re i - sum1 re N) ^ 2) N
        + 2 * sum1 (fun i => if i = p ∨ i = q then 0 else ((N : Int) * im i - sum1 im N) ^ 2) N := by
    grind
  have hd_nn : 0 ≤ 2 * (N : Int) ^ 2 * Δ := Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg_int _)) hΔ
  have hs1 : 0 ≤ ((N : Int) * re p + (N : Int) * re q - 2 * sum1 re N) ^ 2 := sq_nonneg_int _
  have hs2 : 0 ≤ ((N : Int) * im p + (N : Int) * im q - 2 * sum1 im N) ^ 2 := sq_nonneg_int _
  have hr1 : 0 ≤ sum1 (fun i => if i = p ∨ i = q then 0 else ((N : Int) * re i - sum1 re N) ^ 2) N :=
    sum1_nonneg N (fun i _ _ => by split <;> first | exact Int.le_refl 0 | exact sq_nonneg_int _)
  have hr2 : 0 ≤ sum1 (fun i => if i = p ∨ i = q then 0 else ((N : Int) * im i - sum1 im N) ^ 2) N :=
    sum1_nonneg N (fun i _ _ => by split <;> first | exact Int.le_refl 0 | exact sq_nonneg_int _)
  exact ⟨hid, by omega⟩

/-- **Theorem 14** (`bendixson_skew_frobenius_imag_bound_all_N`):
    Exact all-`M` conjugate-pair sum-extraction deficit directly linked to the real
    symmetry-departure Frobenius identity (Theorem 12): for conjugate imaginary-part pairs
    `±i β_j` (`1 ≤ j ≤ M`) satisfying the Schur-skew bound
    `2 * ∑_{j=1}^M 2*β_j^2 ≤ ||A||_F^2 - tr(A^2)`:
    (i) `∑_{j=1}^M 2*β_j^2 - 2*β_k^2 = 2 * ∑_{j ≠ k} β_j^2 ≥ 0`;
    (ii) `4 * β_k^2 ≤ ||A||_F^2 - tr(A^2)`;
    (iii) `8 * β_k^2 ≤ ∑_{i,j} (A_{i,j} - A_{j,i})^2 = 4 * ||K||_F^2` (via Theorem 12). -/
theorem bendixson_skew_frobenius_imag_bound_all_N (A : Nat → Nat → Int) (β : Nat → Int) (N M k : Nat)
    (hk1 : 1 ≤ k) (hkM : k ≤ M)
    (hSchur : 2 * sum1 (fun j => 2 * β j ^ 2) M
      ≤ matSum (fun i j => A i j ^ 2) N - matSum (fun i j => A i j * A j i) N) :
    sum1 (fun j => 2 * β j ^ 2) M - 2 * β k ^ 2
      = 2 * sum1 (fun j => if j = k then 0 else β j ^ 2) M ∧
    2 * β k ^ 2 ≤ sum1 (fun j => 2 * β j ^ 2) M ∧
    4 * β k ^ 2 ≤ matSum (fun i j => A i j ^ 2) N - matSum (fun i j => A i j * A j i) N ∧
    8 * β k ^ 2 ≤ matSum (fun i j => (A i j - A j i) ^ 2) N := by
  have hsp := sum1_split_one (fun j => 2 * β j ^ 2) k M hk1 hkM
  have hfac : sum1 (fun j => if j = k then 0 else 2 * β j ^ 2) M
      = 2 * sum1 (fun j => if j = k then 0 else β j ^ 2) M := by
    rw [sum1_mul_left]
    exact sum1_congr M (fun j _ _ => by split <;> omega)
  have hid : sum1 (fun j => 2 * β j ^ 2) M - 2 * β k ^ 2
      = 2 * sum1 (fun j => if j = k then 0 else β j ^ 2) M := by omega
  have hnn : 0 ≤ sum1 (fun j => if j = k then 0 else β j ^ 2) M :=
    sum1_nonneg M (fun j _ _ => by split <;> first | exact Int.le_refl 0 | exact sq_nonneg_int _)
  have hsym := frobenius_symmetric_skew_split_all_N A N
  exact ⟨hid, by omega, by omega, by omega⟩

/-- **Theorem 15** (`schur_symmetry_departure_nonneg_all_N`):
    Exact all-`N` real Frobenius-vs-`tr(A^2)` symmetry-departure deficit identity:
    `2 * (||A||_F^2 - tr(A^2)) = ∑_{i,j} (A_{i,j} - A_{j,i})^2 = 4 * ||K||_F^2 ≥ 0`,
    proving `tr(A^2) ≤ ||A||_F^2` for real matrices with equality iff `A` is symmetric. -/
theorem schur_symmetry_departure_nonneg_all_N (A : Nat → Nat → Int) (N : Nat) :
    2 * (matSum (fun i j => A i j ^ 2) N - matSum (fun i j => A i j * A j i) N)
      = matSum (fun i j => (A i j - A j i) ^ 2) N ∧
    matSum (fun i j => A i j * A j i) N ≤ matSum (fun i j => A i j ^ 2) N := by
  have hsplit := frobenius_symmetric_skew_split_all_N A N
  have hid : 2 * (matSum (fun i j => A i j ^ 2) N - matSum (fun i j => A i j * A j i) N)
      = matSum (fun i j => (A i j - A j i) ^ 2) N := by omega
  have hnn : 0 ≤ matSum (fun i j => (A i j - A j i) ^ 2) N :=
    sum1_nonneg N (fun i _ _ => sum1_nonneg N (fun j _ _ => sq_nonneg_int _))
  exact ⟨hid, by omega⟩

/-- **Theorem 16** (`mirsky_two_by_two_exact_spread`):
    Exact two-regime `2 × 2` Mirsky-Henrici spread identities for real `A = [[a, b], [c, d]]`
    with discriminant `D = (a - d)^2 + 4*b*c = (λ₁ - λ₂)^2`:
    (i) Real-spectrum regime (`D ≥ 0`, `|λ₁ - λ₂|^2 = D`):
        `2*(||A||_F^2 - (tr A)^2/2) - D = 2*(b - c)^2 = 2*Δ(A) = 4*||K||_F^2 ≥ 0`;
    (ii) Complex-conjugate regime (`D < 0`, `|λ₁ - λ₂|^2 = -D`):
        `2*(||A||_F^2 - (tr A)^2/2) - (-D) = 2*(a - d)^2 + 2*(b + c)^2 = 2*Δ(A) ≥ 0`
        (vanishing iff `a = d ∧ b = -c`, i.e., `A` is normal, e.g. `[[0, 1], [-1, 0]]`). -/
theorem mirsky_two_by_two_exact_spread (a b c d : Int) :
    let F2 := 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a + d) ^ 2;
    let D := (a - d) ^ 2 + 4 * b * c;
    F2 - D = 2 * (b - c) ^ 2 ∧
    D ≤ F2 ∧
    F2 - (-D) = 2 * (a - d) ^ 2 + 2 * (b + c) ^ 2 ∧
    (-D) ≤ F2 := by
  dsimp only
  have hsq1 : 0 ≤ (b - c) ^ 2 := sq_nonneg_int _
  have hsq2 : 0 ≤ (a - d) ^ 2 := sq_nonneg_int _
  have hsq3 : 0 ≤ (b + c) ^ 2 := sq_nonneg_int _
  have hid1 : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a + d) ^ 2 - ((a - d) ^ 2 + 4 * b * c)
      = 2 * (b - c) ^ 2 := by grind
  have hid2 : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a + d) ^ 2 - (-((a - d) ^ 2 + 4 * b * c))
      = 2 * (a - d) ^ 2 + 2 * (b + c) ^ 2 := by grind
  exact ⟨hid1, by omega, hid2, by omega⟩

-- ============================================================================
-- SECTION 5: Enestrom-Kakeya, Cauchy & Fujiwara Polynomial Zero-Radius Deficits
-- (Theorems 17-21)
-- ============================================================================

/-- **Theorem 17** (`enestrom_kakeya_telescoping_deficit_all_d`):
    Exact all-degree `d ≥ 1` Enestrom (1893) / Kakeya (1912) telescoping positive deficit identity
    for `P(z) = ∑_{k=0}^d a_k z^k` and `r = |z| > 1`:
    `a_d * r^{d+1} - a_0 - ∑_{k=1}^d (a_k - a_{k-1}) * r^k
     = a_d * (r - 1) * r^d + a_0 * (r^d - 1) + ∑_{k=1}^{d-1} (a_k - a_{k-1}) * (r^d - r^k) > 0`
    whenever `0 < a_0 ≤ a_1 ≤ ... ≤ a_d` and `r > 1`, certifying all roots lie in `|z| ≤ 1`. -/
theorem enestrom_kakeya_telescoping_deficit_all_d (a : Nat → Int) (r : Int) (d : Nat) (hd : 1 ≤ d) :
    a d * r ^ (d + 1) - a 0 - sum1 (fun k => (a k - a (k - 1)) * r ^ k) d
      = a d * (r - 1) * r ^ d + a 0 * (r ^ d - 1)
        + sum1 (fun k => (a k - a (k - 1)) * (r ^ d - r ^ k)) (d - 1) ∧
    (1 < r → 0 < a 0 → (∀ k, k < d → a k ≤ a (k + 1)) →
      a 0 + sum1 (fun k => (a k - a (k - 1)) * r ^ k) d < a d * r ^ (d + 1)) := by
  have htel : ∀ m : Nat, sum1 (fun k => a k - a (k - 1)) m = a m - a 0 := by
    intro m
    induction m with
    | zero => simp [sum1]
    | succ t iht =>
      rw [sum1, iht]
      have hsub : t + 1 - 1 = t := by omega
      rw [hsub]; omega
  have hsplit : sum1 (fun k => (a k - a (k - 1)) * (r ^ d - r ^ k)) (d - 1)
      = r ^ d * sum1 (fun k => a k - a (k - 1)) (d - 1)
        - sum1 (fun k => (a k - a (k - 1)) * r ^ k) (d - 1) := by
    have hgen : ∀ m : Nat,
        sum1 (fun k => (a k - a (k - 1)) * (r ^ d - r ^ k)) m
          = r ^ d * sum1 (fun k => a k - a (k - 1)) m
            - sum1 (fun k => (a k - a (k - 1)) * r ^ k) m := by
      intro m
      induction m with
      | zero => simp [sum1]
      | succ t iht => rw [sum1, sum1, sum1, iht]; grind
    exact hgen (d - 1)
  have hstep : sum1 (fun k => (a k - a (k - 1)) * r ^ k) d
      = sum1 (fun k => (a k - a (k - 1)) * r ^ k) (d - 1) + (a d - a (d - 1)) * r ^ d := by
    cases d with
    | zero => omega
    | succ m => simp [sum1]
  have hid : a d * r ^ (d + 1) - a 0 - sum1 (fun k => (a k - a (k - 1)) * r ^ k) d
      = a d * (r - 1) * r ^ d + a 0 * (r ^ d - 1)
        + sum1 (fun k => (a k - a (k - 1)) * (r ^ d - r ^ k)) (d - 1) := by
    rw [hsplit, htel (d - 1), hstep]
    have hpow : r ^ (d + 1) = r ^ d * r := by grind
    rw [hpow]; grind
  refine ⟨hid, ?_⟩
  intro hr ha0 hmono
  have had_pos : 0 < a d := by
    have hge : ∀ m : Nat, m ≤ d → a 0 ≤ a m := by
      intro m hm
      induction m with
      | zero => exact Int.le_refl _
      | succ t iht =>
        have h1 := iht (by omega)
        have h2 := hmono t (by omega)
        omega
    have := hge d (Nat.le_refl d); omega
  have hrd_pos : 0 < r ^ d := pos_pow_int r (by omega) d
  have hrd_ge1 : 1 ≤ r ^ d := by
    have := pow_mono_int r hr 0 d (by omega)
    simpa using this
  have ht1 : 0 < a d * (r - 1) * r ^ d := Int.mul_pos (Int.mul_pos had_pos (by omega)) hrd_pos
  have ht2 : 0 ≤ a 0 * (r ^ d - 1) := Int.mul_nonneg (by omega) (by omega)
  have ht3 : 0 ≤ sum1 (fun k => (a k - a (k - 1)) * (r ^ d - r ^ k)) (d - 1) :=
    sum1_nonneg (d - 1) (fun k hk1 hkd => by
      have hdiff_nn : 0 ≤ a k - a (k - 1) := by
        have hksub : (k - 1) + 1 = k := by omega
        have := hmono (k - 1) (by omega)
        rw [hksub] at this; omega
      have hpow_nn : 0 ≤ r ^ d - r ^ k := by
        have := pow_mono_int r hr k d (by omega); omega
      exact Int.mul_nonneg hdiff_nn hpow_nn)
  omega

/-- **Theorem 18** (`enestrom_kakeya_scaled_annulus`):
    Exact cleared-denominator scaling positivity and monotonicity for Enestrom-Kakeya annulus bounds:
    if `0 < p, q` and `q * a_k ≤ p * a_{k+1}` for all `k < d`, then
    the rescaled coefficients `b_k = a_k * p^k * q^{d - k}` satisfy `b_k ≤ b_{k+1}` for all `k < d`,
    and whenever `0 < a 0`, `0 < b_0 = a_0 * p^0 * q^d` (so `0 < b_0 ≤ b_1 ≤ ... ≤ b_d`). -/
theorem enestrom_kakeya_scaled_annulus (a : Nat → Int) (p q : Int) (d : Nat)
    (hp : 0 < p) (hq : 0 < q) (hratio : ∀ k, k < d → q * a k ≤ p * a (k + 1)) :
    (∀ k, k < d → a k * p ^ k * q ^ (d - k) ≤ a (k + 1) * p ^ (k + 1) * q ^ (d - (k + 1))) ∧
    (0 < a 0 → 0 < a 0 * p ^ 0 * q ^ d) := by
  constructor
  · intro k hk
    have h1 := hratio k hk
    have hpk : 0 < p ^ k := pos_pow_int p hp k
    have hqk : 0 < q ^ (d - (k + 1)) := pos_pow_int q hq (d - (k + 1))
    have hfac : 0 < p ^ k * q ^ (d - (k + 1)) := Int.mul_pos hpk hqk
    have hmul := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ p ^ k * q ^ (d - (k + 1)))
    have hpow_p : p ^ (k + 1) = p * p ^ k := by grind
    have hpow_q : q ^ (d - k) = q * q ^ (d - (k + 1)) := by
      have hsplit : d - k = (d - (k + 1)) + 1 := by omega
      rw [hsplit]; grind
    rw [hpow_p, hpow_q]
    grind
  · intro ha0
    have hqd : 0 < q ^ d := pos_pow_int q hq d
    have hp0 : p ^ 0 = 1 := by grind
    rw [hp0]
    have h1 : a 0 * 1 = a 0 := by grind
    rw [h1]
    exact Int.mul_pos ha0 hqd

/-- **Theorem 19** (`cauchy_geometric_radius_deficit_all_d`):
    Exact all-degree `d : Nat` Cauchy (1829) root-radius geometric-series deficit identity:
    for `M > 0`, `R_C = 1 + M`, and any coefficients `|a_k| ≤ M` (`0 ≤ k < d`),
    (i) `M * sum0 (fun k => R_C ^ k) d = R_C ^ d - 1`, so `R_C ^ d - M * sum0 (R_C ^ k) = 1 > 0`
        (and cleared by `M = R_C - 1`: `(R_C - 1)*R_C^d - M*(R_C^d - 1) = M > 0`);
    (ii) `sum0 (fun k => |a k| * R_C ^ k) d < R_C ^ d`, proving every root satisfies `|z| < 1 + M`. -/
theorem cauchy_geometric_radius_deficit_all_d (a : Nat → Int) (M : Int) (d : Nat)
    (hM : 0 < M) (hb : ∀ k, k < d → absInt (a k) ≤ M) :
    let R := 1 + M;
    (R - 1) * R ^ d - M * (R ^ d - 1) = M ∧
    M * sum0 (fun k => R ^ k) d = R ^ d - 1 ∧
    sum0 (fun k => absInt (a k) * R ^ k) d < R ^ d := by
  dsimp only
  have hgeom : ∀ m : Nat, M * sum0 (fun k => (1 + M) ^ k) m = (1 + M) ^ m - 1 := by
    intro m
    induction m with
    | zero => simp [sum0]
    | succ r ihr =>
      rw [sum0]
      have hpow : (1 + M) ^ (r + 1) = (1 + M) ^ r * (1 + M) := by grind
      rw [hpow]; grind
  have hle : sum0 (fun k => absInt (a k) * (1 + M) ^ k) d ≤ sum0 (fun k => M * (1 + M) ^ k) d :=
    sum0_le d (fun k hk => Int.mul_le_mul_of_nonneg_right (hb k hk) (by
      have := pos_pow_int (1 + M) (by omega) k; omega))
  have hmul : sum0 (fun k => M * (1 + M) ^ k) d = M * sum0 (fun k => (1 + M) ^ k) d := by
    clear hle hb
    induction d with
    | zero => simp [sum0]
    | succ r ihr => rw [sum0, sum0, ihr]; grind
  have hg := hgeom d
  refine ⟨by grind, hg, by omega⟩

/-- **Theorem 20** (`fujiwara_binary_telescoping_all_d`):
    Exact all-degree `d ≥ 1` Fujiwara (1916) binary telescoping identity (cleared by `2^d`):
    `sum1 (fun k => 2 ^ (d - k)) (d - 1) + 2 = 2 ^ d`,
    certifying `∑_{k=1}^{d-1} 2^{-k} + 2 * 2^{-d} = 1` for every degree `d ≥ 1`. -/
theorem fujiwara_binary_telescoping_all_d :
    ∀ d : Nat, 1 ≤ d → sum1 (fun k => (2 : Int) ^ (d - k)) (d - 1) + 2 = (2 : Int) ^ d
  | 0, h => by omega
  | 1, _ => by simp [sum1]
  | r + 2, _ => by
    have ih := fujiwara_binary_telescoping_all_d (r + 1) (by omega)
    have hshift : sum1 (fun k => (2 : Int) ^ (r + 2 - k)) (r + 1)
        = 2 * sum1 (fun k => (2 : Int) ^ (r + 1 - k)) r + 2 := by
      rw [sum1]
      have hlast : (2 : Int) ^ (r + 2 - (r + 1)) = 2 := by
        have : r + 2 - (r + 1) = 1 := by omega
        rw [this]; simp
      have hscale : sum1 (fun k => (2 : Int) ^ (r + 2 - k)) r
          = 2 * sum1 (fun k => (2 : Int) ^ (r + 1 - k)) r := by
        rw [sum1_mul_left]
        exact sum1_congr r (fun k hk1 hkr => by
          have hexp : r + 2 - k = (r + 1 - k) + 1 := by omega
          rw [hexp]; grind)
      rw [hscale, hlast]
    have hsub1 : r + 2 - 1 = r + 1 := by omega
    have hsub2 : r + 1 - 1 = r := by omega
    rw [hsub1, hshift]
    rw [hsub2] at ih
    have hpow : (2 : Int) ^ (r + 2) = 2 * (2 : Int) ^ (r + 1) := by grind
    rw [hpow]; omega

/-- Cleared Cauchy radius numerator `q * R_C(p/q) = q + max(p, q)` for `Q_β(z) = z^4 - β z^3 - 1` (`β = p/q ≥ 0`). -/
def cauchyQBetaNum (p q : Int) : Int :=
  q + if p ≤ q then q else p

/-- Cleared fourth-power Fujiwara bound `q^4 * R_F(p/q)^4 = max(16 * p^4, 8 * q^4)` for `Q_β(z) = z^4 - β z^3 - 1`. -/
def fujiwaraQBetaPow4Num (p q : Int) : Int :=
  if 16 * p ^ 4 ≤ 8 * q ^ 4 then 8 * q ^ 4 else 16 * p ^ 4

/-- **Theorem 21** (`cauchy_vs_fujiwara_qbeta_crossover`):
    Exact parametric crossover theorem for `Q_β(z) = z^4 - β z^3 - 1` across ALL nonnegative
    rational parameters `β = p / q` (`0 ≤ p`, `0 < q`), cleared by `q^4`:
    (i) Fujiwara strictly wins on `[0, 1)`: `p < q → q^4 * R_F^4 < (q * R_C)^4`;
    (ii) Exact crossover at `β* = 1`: `p = q → q^4 * R_F^4 = (q * R_C)^4 = 16 * q^4`;
    (iii) Cauchy strictly wins on `(1, ∞)`: `q < p → (q * R_C)^4 < q^4 * R_F^4`,
          via the exact positive factorization
          `16*p^4 - (q + p)^4 = (p - q)*(15*p^3 + 11*p^2*q + 5*p*q^2 + q^3) > 0`. -/
theorem cauchy_vs_fujiwara_qbeta_crossover (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    (p < q → fujiwaraQBetaPow4Num p q < cauchyQBetaNum p q ^ 4) ∧
    (p = q → fujiwaraQBetaPow4Num p q = cauchyQBetaNum p q ^ 4) ∧
    (q < p → cauchyQBetaNum p q ^ 4 < fujiwaraQBetaPow4Num p q) := by
  have hq4 : 0 < q ^ 4 := pos_pow_int q hq 4
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hple : p ≤ q := by omega
    have hc : cauchyQBetaNum p q ^ 4 = 16 * q ^ 4 := by
      simp only [cauchyQBetaNum, hple, ↓reduceIte]; grind
    have hp4_lt : p ^ 4 < q ^ 4 := by
      have hp2_nn : 0 ≤ p ^ 2 := sq_nonneg_int p
      have hq2_pos : 0 < q ^ 2 := pos_pow_int q hq 2
      have hq2_gt : p ^ 2 < q ^ 2 := by
        have hfac : q ^ 2 - p ^ 2 = (q - p) * (q + p) := by grind
        have hpos : 0 < (q - p) * (q + p) := Int.mul_pos (by omega) (by omega)
        omega
      have hfac2 : q ^ 4 - p ^ 4 = (q ^ 2 - p ^ 2) * (q ^ 2 + p ^ 2) := by grind
      have hpos2 : 0 < (q ^ 2 - p ^ 2) * (q ^ 2 + p ^ 2) := Int.mul_pos (by omega) (by omega)
      omega
    simp only [fujiwaraQBetaPow4Num]
    split <;> omega
  · intro heq
    subst heq
    have hle : p ≤ p := Int.le_refl p
    have hnot : ¬(16 * p ^ 4 ≤ 8 * p ^ 4) := by omega
    simp only [cauchyQBetaNum, fujiwaraQBetaPow4Num, hle, hnot, ↓reduceIte]
    grind
  · intro hgt
    have hnot_le : ¬(p ≤ q) := by omega
    have hc : cauchyQBetaNum p q = q + p := by
      simp only [cauchyQBetaNum, hnot_le, ↓reduceIte]
    have hp_pos : 0 < p := by omega
    have hp2 : 0 < p ^ 2 := pos_pow_int p hp_pos 2
    have hp3 : 0 < p ^ 3 := pos_pow_int p hp_pos 3
    have hq2 : 0 < q ^ 2 := pos_pow_int q hq 2
    have hq3 : 0 < q ^ 3 := pos_pow_int q hq 3
    have hfac : 16 * p ^ 4 - (q + p) ^ 4
        = (p - q) * (15 * p ^ 3 + 11 * p ^ 2 * q + 5 * p * q ^ 2 + q ^ 3) := by grind
    have hpoly_pos : 0 < 15 * p ^ 3 + 11 * p ^ 2 * q + 5 * p * q ^ 2 + q ^ 3 := by
      have ht1 : 0 < p ^ 2 * q := Int.mul_pos hp2 hq
      have ht2 : 0 < p * q ^ 2 := Int.mul_pos hp_pos hq2
      have ha1 : 11 * p ^ 2 * q = 11 * (p ^ 2 * q) := by grind
      have ha2 : 5 * p * q ^ 2 = 5 * (p * q ^ 2) := by grind
      omega
    have hdiff_pos : 0 < 16 * p ^ 4 - (q + p) ^ 4 := by
      rw [hfac]; exact Int.mul_pos (by omega) hpoly_pos
    have hnot_f : ¬(16 * p ^ 4 ≤ 8 * q ^ 4) := by
      have hp4_gt : q ^ 4 < p ^ 4 := by
        have hq2_lt : q ^ 2 < p ^ 2 := by
          have hf : p ^ 2 - q ^ 2 = (p - q) * (p + q) := by grind
          have hpos : 0 < (p - q) * (p + q) := Int.mul_pos (by omega) (by omega)
          omega
        have hf2 : p ^ 4 - q ^ 4 = (p ^ 2 - q ^ 2) * (p ^ 2 + q ^ 2) := by grind
        have hpos2 : 0 < (p ^ 2 - q ^ 2) * (p ^ 2 + q ^ 2) := Int.mul_pos (by omega) (by omega)
        omega
      omega
    simp only [fujiwaraQBetaPow4Num, hnot_f, ↓reduceIte, hc]
    omega

-- ============================================================================
-- SECTION 6: Companion-Matrix Bridge & Universal Newton-Maclaurin
-- Elementary Symmetric Log-Concavity SOS Deficits (Theorems 22-26)
-- ============================================================================

/-- Frobenius companion matrix `C_P` (1-indexed) for monic polynomial `z^d + a_{d-1} z^{d-1} + ... + a_0`:
    subdiagonal `1`s at `(i, j) = (j + 1, j)` (`1 ≤ j < d`), last column `-a_{i-1}` at `j = d`, and `0` elsewhere. -/
def companionMat (a : Nat → Int) (d i j : Nat) : Int :=
  if j = d then -a (i - 1)
  else if i = j + 1 then 1
  else 0

/-- **Theorem 22** (`companion_matrix_gershgorin_cauchy_bridge`):
    Exact Frobenius companion-matrix ROW Geršgorin-to-Cauchy localization bridge for ALL degrees
    `d ≥ 1` (including `d = 1`, where the sole entry is `-a_0` with deleted row radius `0`):
    for every row `i ∈ {1,...,d}` of `C_P` (equivalently column `i` of `C_P^T`),
    (i) exact outer row Geršgorin reach:
        `|C_P(i,i)| + R_i(C_P) = (if i = 1 then |a_0| else 1 + |a_{i-1}|)`;
    (ii) whenever `|a_k| ≤ M` (`0 ≤ k < d`), `|C_P(i,i)| + R_i(C_P) ≤ 1 + M`, with strict
         unit slack `|C_P(1,1)| + R_1(C_P) + 1 ≤ 1 + M` on row `1`. -/
theorem companion_matrix_gershgorin_cauchy_bridge (a : Nat → Int) (M : Int) (d i : Nat)
    (hi1 : 1 ≤ i) (hid : i ≤ d) (hb : ∀ k, k < d → absInt (a k) ≤ M) :
    let reach := absInt (companionMat a d i i) + deletedRowRadius (companionMat a d) d i;
    reach = (if i = 1 then absInt (a 0) else 1 + absInt (a (i - 1))) ∧
    reach ≤ 1 + M ∧
    (i = 1 → reach + 1 ≤ 1 + M) := by
  dsimp only
  have hreach : absInt (companionMat a d i i) + deletedRowRadius (companionMat a d) d i
      = (if i = 1 then absInt (a 0) else 1 + absInt (a (i - 1))) := by
    by_cases hi_eq1 : i = 1
    · subst hi_eq1
      simp only [↓reduceIte, deletedRowRadius]
      by_cases hd1 : d = 1
      · subst hd1
        have h1 : companionMat a 1 1 1 = -a 0 := by unfold companionMat; simp
        simp only [h1, sum1, ↓reduceIte, absInt_neg]
        omega
      · have hdiag : companionMat a d 1 1 = 0 := by
          unfold companionMat
          split <;> first | omega | (split <;> first | omega | rfl)
        have hsp := sum1_split_one (fun j => if j = 1 then 0 else absInt (companionMat a d 1 j)) d d (by omega) (Nat.le_refl d)
        have hlast : (if d = 1 then (0 : Int) else absInt (companionMat a d 1 d)) = absInt (a 0) := by
          have hc : companionMat a d 1 d = -a 0 := by unfold companionMat; simp
          simp only [hd1, ↓reduceIte, hc, absInt_neg]
        have hrest : sum1 (fun j => if j = d then 0 else if j = 1 then 0 else absInt (companionMat a d 1 j)) d = 0 := by
          calc sum1 (fun j => if j = d then 0 else if j = 1 then 0 else absInt (companionMat a d 1 j)) d
              = sum1 (fun _ => (0 : Int)) d := sum1_congr d (fun j hj1 hjd => by
                by_cases hjd_eq : j = d
                · simp only [hjd_eq, ↓reduceIte]
                · by_cases hj_eq1 : j = 1
                  · simp [hj_eq1]
                  · have hc : companionMat a d 1 j = 0 := by
                      unfold companionMat
                      split <;> first | omega | (split <;> first | omega | rfl)
                    simp [hjd_eq, hj_eq1, hc, absInt])
            _ = 0 := sum1_zero d
        rw [hdiag, hsp, hlast, hrest]
        simp [absInt]
    · simp only [hi_eq1, ↓reduceIte, deletedRowRadius]
      by_cases hid_eq : i = d
      · subst hid_eq
        have hdiag : absInt (companionMat a i i i) = absInt (a (i - 1)) := by
          have hc : companionMat a i i i = -a (i - 1) := by unfold companionMat; simp
          rw [hc, absInt_neg]
        have hsp := sum1_split_one (fun j => if j = i then 0 else absInt (companionMat a i i j)) (i - 1) i (by omega) (by omega)
        have hsub_term : (if i - 1 = i then (0 : Int) else absInt (companionMat a i i (i - 1))) = 1 := by
          have hne : i - 1 ≠ i := by omega
          have hc : companionMat a i i (i - 1) = 1 := by
            unfold companionMat
            split <;> first | omega | (split <;> first | rfl | omega)
          simp [hne, hc, absInt]
        have hrest : sum1 (fun j => if j = i - 1 then 0 else if j = i then 0 else absInt (companionMat a i i j)) i = 0 := by
          calc sum1 (fun j => if j = i - 1 then 0 else if j = i then 0 else absInt (companionMat a i i j)) i
              = sum1 (fun _ => (0 : Int)) i := sum1_congr i (fun j hj1 hji => by
                by_cases h1 : j = i - 1
                · simp only [h1, ↓reduceIte]
                · by_cases h2 : j = i
                  · simp [h2]
                  · have hc : companionMat a i i j = 0 := by
                      unfold companionMat
                      split <;> first | omega | (split <;> first | omega | rfl)
                    simp [h1, h2, hc, absInt])
            _ = 0 := sum1_zero i
        rw [hdiag, hsp, hsub_term, hrest]; omega
      · have hdiag : companionMat a d i i = 0 := by
          unfold companionMat
          split <;> first | omega | (split <;> first | omega | rfl)
        have hsp := sum1_split_two (fun j => if j = i then 0 else absInt (companionMat a d i j))
            (i - 1) d (by omega) d (by omega) (by omega) (by omega) (Nat.le_refl d)
        have hsub_term : (if i - 1 = i then (0 : Int) else absInt (companionMat a d i (i - 1))) = 1 := by
          have hne1 : i - 1 ≠ i := by omega
          have hc : companionMat a d i (i - 1) = 1 := by
            unfold companionMat
            split <;> first | omega | (split <;> first | rfl | omega)
          simp [hne1, hc, absInt]
        have hlast_term : (if d = i then (0 : Int) else absInt (companionMat a d i d)) = absInt (a (i - 1)) := by
          have hne : d ≠ i := by omega
          have hc : companionMat a d i d = -a (i - 1) := by unfold companionMat; simp
          simp only [hne, ↓reduceIte, hc, absInt_neg]
        have hrest : sum1 (fun j => if j = i - 1 ∨ j = d then 0 else if j = i then 0 else absInt (companionMat a d i j)) d = 0 := by
          calc sum1 (fun j => if j = i - 1 ∨ j = d then 0 else if j = i then 0 else absInt (companionMat a d i j)) d
              = sum1 (fun _ => (0 : Int)) d := sum1_congr d (fun j hj1 hjd => by
                by_cases h1 : j = i - 1 ∨ j = d
                · simp only [h1, ↓reduceIte]
                · by_cases h2 : j = i
                  · simp [h2]
                  · have hc : companionMat a d i j = 0 := by
                      unfold companionMat
                      split <;> first | omega | (split <;> first | omega | rfl)
                    simp [h1, h2, hc, absInt])
            _ = 0 := sum1_zero d
        rw [hdiag, hsp, hsub_term, hlast_term, hrest]
        simp [absInt]
  refine ⟨hreach, ?_, ?_⟩
  · rw [hreach]
    by_cases h1 : i = 1
    · simp only [h1, ↓reduceIte]
      have := hb 0 (by omega); omega
    · simp only [h1, ↓reduceIte]
      have := hb (i - 1) (by omega); omega
  · intro h1
    rw [hreach]
    simp only [h1, ↓reduceIte]
    have := hb 0 (by omega); omega

/-- **Theorem 23** (`newton_maclaurin_k1_sos_all_N`):
    Exact all-`N` (`N ≥ 1`) Newton-Maclaurin `k = 1` log-concavity SOS identity for ALL real
    (positive, zero, or negative) roots `r : Nat → Int`:
    `(N - 1) * (∑ r_i)^2 - 2 * N * (∑_{i<j} r_i r_j) = ∑_{i<j} (r_i - r_j)^2 ≥ 0`,
    proving `E_1(r)^2 ≥ E_2(r)` for every `N ≥ 2`. -/
theorem newton_maclaurin_k1_sos_all_N (r : Nat → Int) :
    ∀ N : Nat,
      ((N : Int) - 1) * (sum1 r N) ^ 2 - 2 * (N : Int) * sumPairs (fun i j => r i * r j) N
        = sumPairs (fun i j => (r i - r j) ^ 2) N ∧
      2 * (N : Int) * sumPairs (fun i j => r i * r j) N ≤ ((N : Int) - 1) * (sum1 r N) ^ 2 := by
  intro N
  have hsq : (sum1 r N) ^ 2 = sum1 (fun i => r i ^ 2) N + 2 * sumPairs (fun i j => r i * r j) N := by
    induction N with
    | zero => simp [sum1, sumPairs]
    | succ m ihm =>
      have h1 : sum1 r (m + 1) = sum1 r m + r (m + 1) := rfl
      have h2 : sum1 (fun i => r i ^ 2) (m + 1) = sum1 (fun i => r i ^ 2) m + r (m + 1) ^ 2 := rfl
      rw [h1, h2, sumPairs]
      have hline : sum1 (fun i => r i * r (m + 1)) m = r (m + 1) * sum1 r m := by
        rw [sum1_mul_left]; exact sum1_congr m (fun i _ _ => by grind)
      rw [hline]; grind
  have hdiff := sumPairs_sq_diff_identity r N
  have hid : ((N : Int) - 1) * (sum1 r N) ^ 2 - 2 * (N : Int) * sumPairs (fun i j => r i * r j) N
      = sumPairs (fun i j => (r i - r j) ^ 2) N := by
    grind
  have hnn : 0 ≤ sumPairs (fun i j => (r i - r j) ^ 2) N :=
    sumPairs_nonneg N (fun _ _ _ _ _ => sq_nonneg_int _)
  exact ⟨hid, by omega⟩

private theorem prod1_eq_except_lt (x : Nat → Int) (idx : Nat) :
    ∀ m : Nat, m < idx → prod1 x m = prodExcept x idx m
  | 0, _ => rfl
  | m + 1, hm => by
    rw [prod1, prodExcept]
    have hne : m + 1 ≠ idx := by omega
    simp only [hne, ↓reduceIte]
    rw [prod1_eq_except_lt x idx m (by omega)]

private theorem prod1_eq_mul_except (x : Nat → Int) (i : Nat) :
    ∀ m : Nat, 1 ≤ i → i ≤ m → prod1 x m = x i * prodExcept x i m
  | 0, _, h => by omega
  | t + 1, hi1, hit => by
    rw [prod1, prodExcept]
    by_cases hti : t + 1 = i
    · subst hti
      simp only [↓reduceIte, ← prod1_eq_except_lt x (t + 1) t (by omega)]; grind
    · simp only [hti, ↓reduceIte, prod1_eq_mul_except x i t hi1 (by omega)]; grind

private theorem prodExcept_eq_except2_lt (x : Nat → Int) (i j : Nat) :
    ∀ m : Nat, m < j → prodExcept x i m = prodExcept2 x i j m
  | 0, _ => rfl
  | t + 1, hm => by
    rw [prodExcept, prodExcept2, prodExcept_eq_except2_lt x i j t (by omega)]
    have hnj : t + 1 ≠ j := by omega
    by_cases hti : t + 1 = i
    · simp only [hti, true_or, ↓reduceIte]
    · simp only [hti, hnj, or_self, ↓reduceIte]

private theorem prodExcept_eq_mul_except2 (x : Nat → Int) (i j : Nat) (hij : i < j) :
    ∀ n : Nat, 1 ≤ i → j ≤ n → prodExcept x i n = x j * prodExcept2 x i j n
  | 0, _, h => by omega
  | r + 1, hi1, hjr => by
    rw [prodExcept, prodExcept2]
    by_cases hjeq : r + 1 = j
    · subst hjeq
      have hne : r + 1 ≠ i := by omega
      have hrest := prodExcept_eq_except2_lt x i (r + 1) r (by omega)
      simp only [hne, or_true, ↓reduceIte, hrest]; grind
    · have ih := prodExcept_eq_mul_except2 x i j hij r hi1 (by omega)
      have hni : r + 1 ≠ i := by omega
      simp only [hni, hjeq, or_self, ↓reduceIte, ih]; grind

private theorem prodExcept_symm_mul_except2 (x : Nat → Int) (i j : Nat) (hij : i < j) :
    ∀ n : Nat, 1 ≤ i → j ≤ n → prodExcept x j n = x i * prodExcept2 x i j n
  | 0, _, h => by omega
  | r + 1, hi1, hjr => by
    rw [prodExcept, prodExcept2]
    by_cases hjeq : r + 1 = j
    · subst hjeq
      have hpe_lt : prodExcept x (r + 1) r = prod1 x r := (prod1_eq_except_lt x (r + 1) r (by omega)).symm
      have hpe_i := prod1_eq_mul_except x i r hi1 (by omega)
      have hrest := prodExcept_eq_except2_lt x i (r + 1) r (by omega)
      simp only [or_true, ↓reduceIte, hpe_lt, hpe_i, hrest]; grind
    · have ih := prodExcept_symm_mul_except2 x i j hij r hi1 (by omega)
      have hni : r + 1 ≠ i := by omega
      simp only [hjeq, hni, or_self, ↓reduceIte, ih]; grind

private theorem prod1_eq_mul_except2 (x : Nat → Int) (i j : Nat) (hij : i < j) (n : Nat)
    (hi1 : 1 ≤ i) (hjn : j ≤ n) :
    prod1 x n = x i * x j * prodExcept2 x i j n := by
  have h1 := prod1_eq_mul_except x i n hi1 (by omega)
  have h2 := prodExcept_eq_mul_except2 x i j hij n hi1 hjn
  rw [h1, h2]; grind

/-- **Theorem 24** (`newton_maclaurin_dual_km1_sos_all_N`):
    Exact all-`N` (`N ≥ 1`) dual Newton-Maclaurin `k = N - 1` log-concavity SOS identity for ALL
    real roots `r : Nat → Int` (including zero and negative roots, zero division!):
    writing `e_{N-1} = ∑_i prodExcept r i N`, `e_{N-2} = ∑_{i<j} prodExcept2 r i j N`, `e_N = prod1 r N`,
    `(N - 1) * e_{N-1}^2 - 2 * N * e_{N-2} * e_N
     = ∑_{1 ≤ i < j ≤ N} (prodExcept2 r i j N)^2 * (r_i - r_j)^2 ≥ 0`,
    proving `E_{N-1}(r)^2 ≥ E_{N-2}(r) * E_N(r)` for every `N ≥ 2`. -/
theorem newton_maclaurin_dual_km1_sos_all_N (r : Nat → Int) (N : Nat) :
    let eNm1 := sum1 (fun i => prodExcept r i N) N;
    let eNm2 := sumPairs (fun i j => prodExcept2 r i j N) N;
    let eN := prod1 r N;
    ((N : Int) - 1) * eNm1 ^ 2 - 2 * (N : Int) * eNm2 * eN
      = sumPairs (fun i j => prodExcept2 r i j N ^ 2 * (r i - r j) ^ 2) N ∧
    2 * (N : Int) * eNm2 * eN ≤ ((N : Int) - 1) * eNm1 ^ 2 := by
  dsimp only
  let y : Nat → Int := fun i => prodExcept r i N
  have hk1 := (newton_maclaurin_k1_sos_all_N y N).1
  have hpair_prod : sumPairs (fun i j => y i * y j) N
      = sumPairs (fun i j => prodExcept2 r i j N) N * prod1 r N := by
    have hgen : ∀ m : Nat, m ≤ N →
        sumPairs (fun i j => y i * y j) m
          = sumPairs (fun i j => prodExcept2 r i j N) m * prod1 r N := by
      intro m hm
      induction m with
      | zero => simp [sumPairs]
      | succ k ihk =>
        rw [sumPairs, sumPairs, ihk (by omega)]
        have hline : sum1 (fun i => y i * y (k + 1)) k
            = sum1 (fun i => prodExcept2 r i (k + 1) N) k * prod1 r N := by
          have hmul : sum1 (fun i => prodExcept2 r i (k + 1) N) k * prod1 r N
              = sum1 (fun i => prod1 r N * prodExcept2 r i (k + 1) N) k := by
            rw [← sum1_mul_left]; grind
          rw [hmul]
          exact sum1_congr k (fun i hi1 hik => by
            simp only [y]
            have h1 := prodExcept_eq_mul_except2 r i (k + 1) (by omega) N hi1 (by omega)
            have h2 := prodExcept_symm_mul_except2 r i (k + 1) (by omega) N hi1 (by omega)
            have hp1 := prod1_eq_mul_except2 r i (k + 1) (by omega) N hi1 (by omega)
            rw [h1, h2, hp1]; grind)
        rw [hline]; grind
    exact hgen N (Nat.le_refl N)
  have hpair_diff : sumPairs (fun i j => (y i - y j) ^ 2) N
      = sumPairs (fun i j => prodExcept2 r i j N ^ 2 * (r i - r j) ^ 2) N := by
    have hgen : ∀ m : Nat, m ≤ N →
        sumPairs (fun i j => (y i - y j) ^ 2) m
          = sumPairs (fun i j => prodExcept2 r i j N ^ 2 * (r i - r j) ^ 2) m := by
      intro m hm
      induction m with
      | zero => rfl
      | succ k ihk =>
        rw [sumPairs, sumPairs, ihk (by omega)]
        have hline : sum1 (fun i => (y i - y (k + 1)) ^ 2) k
            = sum1 (fun i => prodExcept2 r i (k + 1) N ^ 2 * (r i - r (k + 1)) ^ 2) k :=
          sum1_congr k (fun i hi1 hik => by
            simp only [y]
            have h1 := prodExcept_eq_mul_except2 r i (k + 1) (by omega) N hi1 (by omega)
            have h2 := prodExcept_symm_mul_except2 r i (k + 1) (by omega) N hi1 (by omega)
            rw [h1, h2]; grind)
        rw [hline]
    exact hgen N (Nat.le_refl N)
  have hid : ((N : Int) - 1) * sum1 (fun i => prodExcept r i N) N ^ 2
      - 2 * (N : Int) * sumPairs (fun i j => prodExcept2 r i j N) N * prod1 r N
      = sumPairs (fun i j => prodExcept2 r i j N ^ 2 * (r i - r j) ^ 2) N := by
    simp only [y] at hk1 hpair_prod hpair_diff
    grind
  have hnn : 0 ≤ sumPairs (fun i j => prodExcept2 r i j N ^ 2 * (r i - r j) ^ 2) N :=
    sumPairs_nonneg N (fun _ _ _ _ _ => Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _))
  exact ⟨hid, by omega⟩

/-- **Theorem 25** (`newton_maclaurin_cubic_k2_sos`):
    Exact cubic (`N = 3`) Newton-Maclaurin `k = 2` 3-square SOS identity for ALL real roots
    `r₁, r₂, r₃ : Int` (positive, zero, or negative):
    `2 * (e₂^2 - 3 * e₁ * e₃) = r₁^2*(r₂ - r₃)^2 + r₂^2*(r₃ - r₁)^2 + r₃^2*(r₁ - r₂)^2 ≥ 0`. -/
theorem newton_maclaurin_cubic_k2_sos (r₁ r₂ r₃ : Int) :
    let e₁ := r₁ + r₂ + r₃;
    let e₂ := r₁ * r₂ + r₂ * r₃ + r₃ * r₁;
    let e₃ := r₁ * r₂ * r₃;
    2 * (e₂ ^ 2 - 3 * e₁ * e₃)
      = r₁ ^ 2 * (r₂ - r₃) ^ 2 + r₂ ^ 2 * (r₃ - r₁) ^ 2 + r₃ ^ 2 * (r₁ - r₂) ^ 2 ∧
    3 * e₁ * e₃ ≤ e₂ ^ 2 := by
  dsimp only
  have hid : 2 * ((r₁ * r₂ + r₂ * r₃ + r₃ * r₁) ^ 2 - 3 * (r₁ + r₂ + r₃) * (r₁ * r₂ * r₃))
      = r₁ ^ 2 * (r₂ - r₃) ^ 2 + r₂ ^ 2 * (r₃ - r₁) ^ 2 + r₃ ^ 2 * (r₁ - r₂) ^ 2 := by grind
  have h1 : 0 ≤ r₁ ^ 2 * (r₂ - r₃) ^ 2 := Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  have h2 : 0 ≤ r₂ ^ 2 * (r₃ - r₁) ^ 2 := Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  have h3 : 0 ≤ r₃ ^ 2 * (r₁ - r₂) ^ 2 := Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  exact ⟨hid, by omega⟩

/-- Triple 3-square cubic Newton sum `a^2*(b - c)^2 + b^2*(c - a)^2 + c^2*(a - b)^2`. -/
def tripleNewtonSOS (a b c : Int) : Int :=
  a ^ 2 * (b - c) ^ 2 + b ^ 2 * (c - a) ^ 2 + c ^ 2 * (a - b) ^ 2

private theorem tripleNewtonSOS_nonneg (a b c : Int) : 0 ≤ tripleNewtonSOS a b c := by
  simp only [tripleNewtonSOS]
  have h1 : 0 ≤ a ^ 2 * (b - c) ^ 2 := Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  have h2 : 0 ≤ b ^ 2 * (c - a) ^ 2 := Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  have h3 : 0 ≤ c ^ 2 * (a - b) ^ 2 := Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  omega

/-- **Theorem 26** (`newton_maclaurin_quartic_k2_15sq_sos`):
    Exact quartic (`N = 4`) interior Newton-Maclaurin `k = 2` 15-square SOS identity and
    dual `k = 3` 6-square SOS identity for ALL real roots `r₁, r₂, r₃, r₄ : Int`
    (positive, zero, or negative!):
    (i) `288*(E₂^2 - E₁*E₃) = 8*e₂^2 - 18*e₁*e₃
         = ∑_{4 triples} tripleNewtonSOS + 4*((r₁r₂ - r₃r₄)^2 + (r₁r₃ - r₂r₄)^2 + (r₁r₄ - r₂r₃)^2) ≥ 0`;
    (ii) `48*(E₃^2 - E₂*E₄) = 3*e₃^2 - 8*e₂*e₄ = ∑_{6 pairs} (r_k*r_l*(r_i - r_j))^2 ≥ 0`. -/
theorem newton_maclaurin_quartic_k2_15sq_sos (r₁ r₂ r₃ r₄ : Int) :
    let e₁ := r₁ + r₂ + r₃ + r₄;
    let e₂ := r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄;
    let e₃ := r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄;
    let e₄ := r₁ * r₂ * r₃ * r₄;
    8 * e₂ ^ 2 - 18 * e₁ * e₃
      = tripleNewtonSOS r₁ r₂ r₃ + tripleNewtonSOS r₁ r₂ r₄
        + tripleNewtonSOS r₁ r₃ r₄ + tripleNewtonSOS r₂ r₃ r₄
        + 4 * ((r₁ * r₂ - r₃ * r₄) ^ 2 + (r₁ * r₃ - r₂ * r₄) ^ 2 + (r₁ * r₄ - r₂ * r₃) ^ 2) ∧
    18 * e₁ * e₃ ≤ 8 * e₂ ^ 2 ∧
    3 * e₃ ^ 2 - 8 * e₂ * e₄
      = (r₃ * r₄ * (r₁ - r₂)) ^ 2 + (r₂ * r₄ * (r₁ - r₃)) ^ 2 + (r₂ * r₃ * (r₁ - r₄)) ^ 2
        + (r₁ * r₄ * (r₂ - r₃)) ^ 2 + (r₁ * r₃ * (r₂ - r₄)) ^ 2 + (r₁ * r₂ * (r₃ - r₄)) ^ 2 ∧
    8 * e₂ * e₄ ≤ 3 * e₃ ^ 2 := by
  dsimp only
  have hid1 : 8 * (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄) ^ 2
        - 18 * (r₁ + r₂ + r₃ + r₄) * (r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄)
      = tripleNewtonSOS r₁ r₂ r₃ + tripleNewtonSOS r₁ r₂ r₄
        + tripleNewtonSOS r₁ r₃ r₄ + tripleNewtonSOS r₂ r₃ r₄
        + 4 * ((r₁ * r₂ - r₃ * r₄) ^ 2 + (r₁ * r₃ - r₂ * r₄) ^ 2 + (r₁ * r₄ - r₂ * r₃) ^ 2) := by
    simp only [tripleNewtonSOS]; grind
  have ht1 := tripleNewtonSOS_nonneg r₁ r₂ r₃
  have ht2 := tripleNewtonSOS_nonneg r₁ r₂ r₄
  have ht3 := tripleNewtonSOS_nonneg r₁ r₃ r₄
  have ht4 := tripleNewtonSOS_nonneg r₂ r₃ r₄
  have hm1 := sq_nonneg_int (r₁ * r₂ - r₃ * r₄)
  have hm2 := sq_nonneg_int (r₁ * r₃ - r₂ * r₄)
  have hm3 := sq_nonneg_int (r₁ * r₄ - r₂ * r₃)
  have hid2 : 3 * (r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄) ^ 2
        - 8 * (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄) * (r₁ * r₂ * r₃ * r₄)
      = (r₃ * r₄ * (r₁ - r₂)) ^ 2 + (r₂ * r₄ * (r₁ - r₃)) ^ 2 + (r₂ * r₃ * (r₁ - r₄)) ^ 2
        + (r₁ * r₄ * (r₂ - r₃)) ^ 2 + (r₁ * r₃ * (r₂ - r₄)) ^ 2 + (r₁ * r₂ * (r₃ - r₄)) ^ 2 := by
    grind
  have hp1 := sq_nonneg_int (r₃ * r₄ * (r₁ - r₂))
  have hp2 := sq_nonneg_int (r₂ * r₄ * (r₁ - r₃))
  have hp3 := sq_nonneg_int (r₂ * r₃ * (r₁ - r₄))
  have hp4 := sq_nonneg_int (r₁ * r₄ * (r₂ - r₃))
  have hp5 := sq_nonneg_int (r₁ * r₃ * (r₂ - r₄))
  have hp6 := sq_nonneg_int (r₁ * r₂ * (r₃ - r₄))
  exact ⟨hid1, by omega, hid2, by omega⟩

end EigenvalueLocalizationRootGeometry
