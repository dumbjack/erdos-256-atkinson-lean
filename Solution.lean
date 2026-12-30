/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 256 — Atkinson's Upper Bound and Erdős–Szekeres Limit

Proves two theorems from `FormalConjectures/ErdosProblems/256.lean`:
1. `Erdos256.erdos_256.variants.atkinson` (Atkinson 1961):
   $$\log f(n) \ll n^{1/2} \log n.$$
2. `Erdos256.erdos_256.variants.nthRoot_tendsto` (Erdős–Szekeres 1959):
   $$\lim_{n \to \infty} f(n)^{1/n} = 1.$$

The upper bound uses the Fejér-weighted multiset of exponents ($k$ repeated $p + 1 - k$ times for
$1 \le k \le p$) together with radial damping $|1 - z|^2 \le r^{-1} |1 - r z|^2$ ($r = 1 - 1/p$),
the power series $-\log(1 - r z) = \sum_{m \ge 1} (r z)^m / m$, and the Fejér positivity identity
$\sum_{k=1}^p (p + 1 - k) \operatorname{Re}(u^k) \ge -(p + 1)/2$ for $|u| = 1$.
-/

@[expose] public section

notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

open Polynomial Metric Filter Real

open scoped Asymptotics

namespace Erdos256

/-- The supremum of $\lvert\prod_i (1 - z^{a_i})\rvert$ on the unit circle. -/
noncomputable def supNorm {n : ℕ} (a : Fin n → ℕ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖∏ i, (1 - z ^ a i)‖) '' sphere (0 : ℂ) 1)

/--
$f(n)$ is the largest constant such that
$\max_{|z|=1} \lvert\prod_i (1 - z^{a_i})\rvert \ge f(n)$
for every integers $1 \le a_1 \le \cdots \le a_n$.
-/
noncomputable def f (n : ℕ) : ℝ :=
  sInf {M | ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i) ∧ Monotone a ∧ M = supNorm a}

/-! ### Part 1: Basic bounds and lower bound $f(n) \ge 1$ -/

private noncomputable def prodPoly {n : ℕ} (a : Fin n → ℕ) : ℤ[X] := ∏ i, (1 - X ^ a i)

private lemma coeff_zero_prodPoly {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) :
    (prodPoly a).coeff 0 = 1 := by
  rw [prodPoly, Polynomial.coeff_zero_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have h0 : a i ≠ 0 := by have := ha i; omega
  simp [coeff_X_pow, h0.symm]

private lemma norm_prod_le_two_pow {n : ℕ} (a : Fin n → ℕ) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ‖∏ i, (1 - z ^ a i)‖ ≤ 2 ^ n := by
  rw [mem_sphere_zero_iff_norm] at hz
  rw [norm_prod]
  calc
    ∏ i, ‖1 - z ^ a i‖ ≤ ∏ _i : Fin n, (2 : ℝ) := by
      gcongr with i
      calc
        ‖1 - z ^ a i‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ a i‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hz]; norm_num
    _ = 2 ^ n := by simp

private lemma bddAbove_image {n : ℕ} (a : Fin n → ℕ) :
    BddAbove ((fun z : ℂ ↦ ‖∏ i, (1 - z ^ a i)‖) '' sphere (0 : ℂ) 1) := by
  refine ⟨2 ^ n, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact norm_prod_le_two_pow a hz

private lemma bddBelow_fSet (n : ℕ) :
    BddBelow {M | ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i) ∧ Monotone a ∧ M = supNorm a} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨a, -, -, rfl⟩
  exact (norm_nonneg _).trans (le_csSup (bddAbove_image a) ⟨1, by simp, rfl⟩)

private lemma const_one_mem_fSet (n : ℕ) :
    supNorm (fun _ : Fin n ↦ 1) ∈
      {M | ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i) ∧ Monotone a ∧ M = supNorm a} :=
  ⟨fun _ ↦ 1, fun _ ↦ le_rfl, monotone_const, rfl⟩

private lemma circleAverage_ge_one {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) :
    (1 : ℝ) ≤ circleAverage (fun z : ℂ ↦ ‖∏ i, (1 - z ^ a i)‖ ^ 2) 0 1 := by
  set Q : ℂ[X] := (prodPoly a).map (Int.castRingHom ℂ)
  have hQ : ∀ z : ℂ, Q.eval z = ∏ i, (1 - z ^ a i) := by
    intro z
    simp [Q, prodPoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_pow, Polynomial.map_X, eval_prod, eval_sub, eval_one, eval_pow, eval_X]
  have hQ0 : Q.coeff 0 = 1 := by
    simp [Q, coeff_map, coeff_zero_prodPoly a ha]
  have h0mem : (0 : ℕ) ∈ Q.support := by
    rw [mem_support_iff, hQ0]
    exact one_ne_zero
  simp_rw [← hQ, ← sum_sq_norm_coeff_eq_circleAverage]
  calc
    (1 : ℝ) = ‖Q.coeff 0‖ ^ 2 := by rw [hQ0, norm_one, one_pow]
    _ ≤ ∑ i ∈ Q.support, ‖Q.coeff i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i ↦ ‖Q.coeff i‖ ^ 2) (fun i _ ↦ sq_nonneg _) h0mem

private lemma one_le_supNorm {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) :
    1 ≤ supNorm a := by
  have hle : ∀ z ∈ sphere (0 : ℂ) 1, ‖∏ i, (1 - z ^ a i)‖ ≤ supNorm a :=
    fun z hz ↦ le_csSup (bddAbove_image a) ⟨z, hz, rfl⟩
  have h0 : 0 ≤ supNorm a := (norm_nonneg _).trans (hle 1 (by simp))
  have hcont : Continuous (fun z : ℂ ↦ ‖∏ i, (1 - z ^ a i)‖ ^ 2) := by fun_prop
  have havg : circleAverage (fun z : ℂ ↦ ‖∏ i, (1 - z ^ a i)‖ ^ 2) 0 1 ≤ supNorm a ^ 2 := by
    refine circleAverage_mono_on_of_le_circle hcont.continuousOn.circleIntegrable' fun z hz ↦ ?_
    rw [abs_one] at hz
    gcongr
    exact hle z hz
  rw [← Real.sqrt_one, ← Real.sqrt_sq h0]
  exact Real.sqrt_le_sqrt ((circleAverage_ge_one a ha).trans havg)

private lemma one_le_f (n : ℕ) : 1 ≤ f n := by
  refine le_csInf ⟨_, const_one_mem_fSet n⟩ ?_
  rintro _ ⟨a, ha, -, rfl⟩
  exact one_le_supNorm a ha

/-! ### Part 2: Radial damping, power series, and Fejér positivity -/

/-- For `‖w‖ = 1` and `r ∈ (0, 1)`, `r * ‖1 - w‖^2 ≤ ‖1 - r * w‖^2`. -/
private lemma mul_norm_one_sub_sq_le {w : ℂ} (hw : ‖w‖ = 1) {r : ℝ} :
    r * ‖1 - w‖ ^ 2 ≤ ‖1 - (r : ℂ) * w‖ ^ 2 := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.sq_norm w
    rw [hw, one_pow, Complex.normSq_apply] at h
    linarith
  have h1 : ‖1 - w‖ ^ 2 = 2 - 2 * w.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    nlinarith
  have h2 : ‖1 - (r : ℂ) * w‖ ^ 2 = 1 - 2 * r * w.re + r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
      zero_sub]
    nlinarith
  rw [h1, h2]
  nlinarith [sq_nonneg (1 - r)]

/-- Power series for `log ‖1 - r * w‖` when `‖w‖ = 1` and `0 < r < 1`. -/
private lemma hasSum_log_norm_one_sub {w : ℂ} (hw : ‖w‖ = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun m : ℕ ↦ (r ^ (m + 1) / (m + 1 : ℝ)) * (w ^ (m + 1)).re)
      (-Real.log ‖1 - (r : ℂ) * w‖) := by
  have hnorm : ‖(r : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hw, mul_one]
    exact hr1
  have hcsum := Complex.hasSum_taylorSeries_neg_log' hnorm
  have hre := Complex.reCLM.hasSum hcsum
  have hne : (1 : ℂ) - (r : ℂ) * w ≠ 0 := by
    intro h
    have h1 : ‖(r : ℂ) * w‖ = 1 := by
      have : (r : ℂ) * w = 1 := (sub_eq_zero.mp h).symm
      rw [this, norm_one]
    linarith
  have hlog : (Complex.reCLM (-Complex.log (1 - (r : ℂ) * w))) = -Real.log ‖1 - (r : ℂ) * w‖ := by
    simp [Complex.log_re]
  rw [hlog] at hre
  refine hre.congr_fun fun m ↦ ?_
  simp only [Complex.reCLM_apply, mul_pow, ← Complex.ofReal_pow]
  have hcast : ((r ^ (m + 1) : ℝ) : ℂ) * w ^ (m + 1) / ((m : ℂ) + 1) =
      (((r ^ (m + 1) / (m + 1 : ℝ) : ℝ) : ℂ)) * w ^ (m + 1) := by
    push_cast
    ring
  rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Fejér positivity identity: for `‖u‖ = 1`, `∑_{k=1}^p (p + 1 - k) Re(u^k) ≥ -(p + 1) / 2`. -/
private lemma fejer_sum_ge (u : ℂ) (hu : ‖u‖ = 1) (p : ℕ) :
    -((p + 1 : ℝ) / 2) ≤ ∑ k ∈ Finset.Icc 1 p, ((p + 1 - k : ℕ) : ℝ) * (u ^ k).re := by
  -- Use 0 ≤ ‖∑_{j=0}^p u^j‖^2 = (p + 1) + 2 * ∑_{k=1}^p (p + 1 - k) Re(u^k)
  have huc : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
  have hpow_conj : ∀ a b : ℕ, a ≤ b → u ^ b * starRingEnd ℂ (u ^ a) = u ^ (b - a) := by
    intro a b hab
    rw [map_pow]
    conv_lhs => rw [show b = (b - a) + a by omega]
    rw [pow_add, mul_assoc, ← mul_pow, huc, one_pow, mul_one]
  -- Expand ‖∑_{j ∈ range (p+1)} u^j‖^2 as real part of double sum
  have hnorm_sq : (‖∑ j ∈ Finset.range (p + 1), u ^ j‖ ^ 2 : ℝ) =
      ∑ j ∈ Finset.range (p + 1), ∑ l ∈ Finset.range (p + 1),
        (u ^ j * starRingEnd ℂ (u ^ l)).re := by
    have h1 : ((‖∑ j ∈ Finset.range (p + 1), u ^ j‖ ^ 2 : ℝ) : ℂ) =
        (∑ j ∈ Finset.range (p + 1), u ^ j) * starRingEnd ℂ (∑ l ∈ Finset.range (p + 1), u ^ l) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : (∑ j ∈ Finset.range (p + 1), u ^ j) * starRingEnd ℂ (∑ l ∈ Finset.range (p + 1), u ^ l) =
        ∑ j ∈ Finset.range (p + 1), ∑ l ∈ Finset.range (p + 1),
          u ^ j * starRingEnd ℂ (u ^ l) := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
    have hre := congrArg Complex.re (h1.trans h2)
    rw [Complex.ofReal_re] at hre
    simpa [Complex.re_sum] using hre
  -- Evaluate the double sum by induction on p
  have hdouble : ∀ q : ℕ,
      ∑ j ∈ Finset.range (q + 1), ∑ l ∈ Finset.range (q + 1),
        (u ^ j * starRingEnd ℂ (u ^ l)).re =
      (q + 1 : ℝ) + 2 * ∑ k ∈ Finset.Icc 1 q, ((q + 1 - k : ℕ) : ℝ) * (u ^ k).re := by
    intro q
    induction q with
    | zero =>
        simp
    | succ q ih =>
        rw [Finset.sum_range_succ]
        conv_lhs =>
          arg 1
          arg 2
          ext j
          rw [Finset.sum_range_succ]
        conv_lhs =>
          arg 2
          rw [Finset.sum_range_succ]
        rw [Finset.sum_add_distrib, ih]
        -- New terms: diagonal (q+1, q+1) = 1, plus off-diagonal (j, q+1) and (q+1, l) for j,l ≤ q
        have hdiag : (u ^ (q + 1) * starRingEnd ℂ (u ^ (q + 1))).re = 1 := by
          rw [hpow_conj _ _ le_rfl, Nat.sub_self, pow_zero, Complex.one_re]
        have hoff1 : ∑ l ∈ Finset.range (q + 1), (u ^ (q + 1) * starRingEnd ℂ (u ^ l)).re =
            ∑ k ∈ Finset.Icc 1 (q + 1), (u ^ k).re := by
          refine Finset.sum_bij (fun l _ ↦ q + 1 - l) ?_ ?_ ?_ ?_
          · intro l hl; rw [Finset.mem_range] at hl; rw [Finset.mem_Icc]; omega
          · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
          · intro k hk; rw [Finset.mem_Icc] at hk
            exact ⟨q + 1 - k, by rw [Finset.mem_range]; omega, by omega⟩
          · intro l hl; rw [Finset.mem_range] at hl
            rw [hpow_conj l (q + 1) (by omega)]
        have hoff2 : ∑ j ∈ Finset.range (q + 1), (u ^ j * starRingEnd ℂ (u ^ (q + 1))).re =
            ∑ k ∈ Finset.Icc 1 (q + 1), (u ^ k).re := by
          have hconj : ∀ j ∈ Finset.range (q + 1),
              (u ^ j * starRingEnd ℂ (u ^ (q + 1))).re =
                (u ^ (q + 1) * starRingEnd ℂ (u ^ j)).re := by
            intro j _
            have h := Complex.conj_re (u ^ (q + 1) * starRingEnd ℂ (u ^ j))
            simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at h
            rw [← h, mul_comm]
          rw [Finset.sum_congr rfl hconj, hoff1]
        -- Split Icc 1 (q + 1) = Icc 1 q ∪ {q + 1}
        have hsplit : ∑ k ∈ Finset.Icc 1 (q + 1), ((q + 1 + 1 - k : ℕ) : ℝ) * (u ^ k).re =
            (∑ k ∈ Finset.Icc 1 q, ((q + 1 - k : ℕ) : ℝ) * (u ^ k).re) +
            ∑ k ∈ Finset.Icc 1 (q + 1), (u ^ k).re := by
          have hIcc : Finset.Icc 1 (q + 1) = insert (q + 1) (Finset.Icc 1 q) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : q + 1 ∉ Finset.Icc 1 q := by simp
          rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
          have hterm : ((q + 1 + 1 - (q + 1) : ℕ) : ℝ) * (u ^ (q + 1)).re = (u ^ (q + 1)).re := by
            simp
          rw [hterm]
          have hsum_eq : ∑ k ∈ Finset.Icc 1 q, ((q + 1 + 1 - k : ℕ) : ℝ) * (u ^ k).re =
              (∑ k ∈ Finset.Icc 1 q, ((q + 1 - k : ℕ) : ℝ) * (u ^ k).re) +
              ∑ k ∈ Finset.Icc 1 q, (u ^ k).re := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            have hnat : q + 1 + 1 - k = (q + 1 - k) + 1 := by omega
            rw [hnat, Nat.cast_add, Nat.cast_one]
            ring
          rw [hsum_eq]
          ring
        rw [hdiag, hoff1, hoff2, hsplit]
        push_cast
        ring
  have hnonneg : 0 ≤ ‖∑ j ∈ Finset.range (p + 1), u ^ j‖ ^ 2 := sq_nonneg _
  rw [hnorm_sq, hdouble p] at hnonneg
  linarith

/-- Fejér-weighted product bound on the unit circle for `p ≥ 2`:
`∏_{k=1}^p ‖1 - z^k‖^(p + 1 - k) ≤ exp ((p + 1) / 2 * (1 + log p))`. -/
private lemma fejer_prod_le {p : ℕ} (hp : 2 ≤ p) {z : ℂ} (hz : ‖z‖ = 1) :
    ∏ k ∈ Finset.Icc 1 p, ‖1 - z ^ k‖ ^ (p + 1 - k) ≤
      Real.exp (((p + 1 : ℝ) / 2) * (1 + Real.log p)) := by
  by_cases hzero : ∃ k ∈ Finset.Icc 1 p, z ^ k = 1
  · obtain ⟨k₀, hk₀, hzk₀⟩ := hzero
    have hprod0 : ∏ k ∈ Finset.Icc 1 p, ‖1 - z ^ k‖ ^ (p + 1 - k) = 0 := by
      refine Finset.prod_eq_zero hk₀ ?_
      have hpos : p + 1 - k₀ ≠ 0 := by rw [Finset.mem_Icc] at hk₀; omega
      simp [hzk₀, zero_pow hpos]
    rw [hprod0]
    exact (Real.exp_pos _).le
  · push Not at hzero
    have hp_pos : (0 : ℝ) < p := by positivity
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      linarith
    let r : ℝ := 1 - 1 / (p : ℝ)
    have hr0 : 0 < r := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      have : 1 / (p : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      linarith
    have hr1 : r < 1 := by
      have : 0 < 1 / (p : ℝ) := by positivity
      linarith
    have h1mr : 1 - r = 1 / (p : ℝ) := by simp [r]
    -- Show ∑ (p + 1 - k) * log ‖1 - z^k‖ ≤ (p + 1) / 2 * (1 + log p)
    have hlog_sum : ∑ k ∈ Finset.Icc 1 p, ((p + 1 - k : ℕ) : ℝ) * Real.log ‖1 - z ^ k‖ ≤
        ((p + 1 : ℝ) / 2) * (1 + Real.log p) := by
      -- Step A: for each k, log ‖1 - z^k‖ ≤ -(1/2) log r + log ‖1 - r * z^k‖
      have hstepA : ∀ k ∈ Finset.Icc 1 p,
          Real.log ‖1 - z ^ k‖ ≤ -(1 / 2) * Real.log r + Real.log ‖1 - (r : ℂ) * z ^ k‖ := by
        intro k hk
        have hzk_norm : ‖z ^ k‖ = 1 := by rw [norm_pow, hz, one_pow]
        have hpos1 : 0 < ‖1 - z ^ k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (hzero k hk)))
        have hsq := mul_norm_one_sub_sq_le hzk_norm (r := r)
        have hpos2 : 0 < ‖1 - (r : ℂ) * z ^ k‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h => by
            have hnorm := congrArg norm h
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
              hzk_norm, mul_one] at hnorm
            linarith)
        have hlog := Real.log_le_log (by positivity) hsq
        rw [Real.log_mul hr0.ne' (pow_ne_zero 2 hpos1.ne'), Real.log_pow, Real.log_pow] at hlog
        push_cast at hlog
        linarith
      -- Step B: sum over k ∈ Icc 1 p with weights c_k = p + 1 - k
      have hsum_A : ∑ k ∈ Finset.Icc 1 p, ((p + 1 - k : ℕ) : ℝ) * Real.log ‖1 - z ^ k‖ ≤
          (∑ k ∈ Finset.Icc 1 p, ((p + 1 - k : ℕ) : ℝ)) * (-(1 / 2) * Real.log r) +
          ∑ k ∈ Finset.Icc 1 p, ((p + 1 - k : ℕ) : ℝ) * Real.log ‖1 - (r : ℂ) * z ^ k‖ := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have h1 := mul_le_mul_of_nonneg_left (hstepA k hk) (Nat.cast_nonneg (p + 1 - k))
        linarith
      -- Step C: evaluate ∑ (p + 1 - k) = p * (p + 1) / 2
      have hsum_c : ∑ k ∈ Finset.Icc 1 p, ((p + 1 - k : ℕ) : ℝ) = (p : ℝ) * (p + 1) / 2 := by
        have hnat : ∑ k ∈ Finset.Icc 1 p, (p + 1 - k) = ∑ j ∈ Finset.range p, (j + 1) := by
          refine Finset.sum_bij (fun k _ ↦ p - k) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
          · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨p - j, by rw [Finset.mem_Icc]; omega, by omega⟩
          · intro k hk; rw [Finset.mem_Icc] at hk; omega
        have htri : ∑ j ∈ Finset.range p, (j + 1) = p * (p + 1) / 2 := by
          have h2 : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range m, (j + 1) = m * (m + 1) := by
            intro m
            induction m with
            | zero => simp
            | succ q ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
          have := h2 p
          omega
        have hcast : (∑ k ∈ Finset.Icc 1 p, ((p + 1 - k : ℕ) : ℝ)) =
            ((p * (p + 1) / 2 : ℕ) : ℝ) := by
          rw [← Nat.cast_sum, hnat, htri]
        rw [hcast]
        have hdvd : 2 ∣ p * (p + 1) := (Nat.even_mul_succ_self p).two_dvd
        rw [Nat.cast_div hdvd (by norm_num)]
        push_cast; ring
      -- Step D: bound the series ∑ c_k * log ‖1 - r * z^k‖ ≤ ((p + 1) / 2) * log p
      have hseries : ∑ k ∈ Finset.Icc 1 p, ((p + 1 - k : ℕ) : ℝ) * Real.log ‖1 - (r : ℂ) * z ^ k‖ ≤
          ((p + 1 : ℝ) / 2) * Real.log p := by
        have hterm_hasSum : ∀ k ∈ Finset.Icc 1 p,
            HasSum (fun m : ℕ ↦ ((p + 1 - k : ℕ) : ℝ) *
              ((r ^ (m + 1) / (m + 1 : ℝ)) * ((z ^ k) ^ (m + 1)).re))
              (((p + 1 - k : ℕ) : ℝ) * (-Real.log ‖1 - (r : ℂ) * z ^ k‖)) := by
          intro k _
          exact (hasSum_log_norm_one_sub (by rw [norm_pow, hz, one_pow]) hr0 hr1).mul_left _
        have hsum_hasSum : HasSum (fun m : ℕ ↦ ∑ k ∈ Finset.Icc 1 p,
            ((p + 1 - k : ℕ) : ℝ) * ((r ^ (m + 1) / (m + 1 : ℝ)) * ((z ^ k) ^ (m + 1)).re))
            (∑ k ∈ Finset.Icc 1 p, ((p + 1 - k : ℕ) : ℝ) * (-Real.log ‖1 - (r : ℂ) * z ^ k‖)) :=
          hasSum_sum hterm_hasSum
        have hlogp_hasSum : HasSum (fun m : ℕ ↦ -(((p + 1 : ℝ) / 2) * (r ^ (m + 1) / (m + 1 : ℝ))))
            (-(((p + 1 : ℝ) / 2) * Real.log p)) := by
          have hr_abs : |r| < 1 := by rw [abs_of_pos hr0]; exact hr1
          have h1' : HasSum (fun m : ℕ ↦ r ^ (m + 1) / (m + 1 : ℝ)) (-Real.log (1 - r)) := by
            simpa [Nat.cast_add, Nat.cast_one] using hasSum_pow_div_log_of_abs_lt_one hr_abs
          rw [h1mr, one_div, Real.log_inv, neg_neg] at h1'
          exact (h1'.mul_left ((p + 1 : ℝ) / 2)).neg
        have hle_term : ∀ m : ℕ,
            -(((p + 1 : ℝ) / 2) * (r ^ (m + 1) / (m + 1 : ℝ))) ≤
            ∑ k ∈ Finset.Icc 1 p,
              ((p + 1 - k : ℕ) : ℝ) * ((r ^ (m + 1) / (m + 1 : ℝ)) * ((z ^ k) ^ (m + 1)).re) := by
          intro m
          have hfejer := fejer_sum_ge (z ^ (m + 1)) (by rw [norm_pow, hz, one_pow]) p
          have hcomm : ∑ k ∈ Finset.Icc 1 p,
              ((p + 1 - k : ℕ) : ℝ) * ((r ^ (m + 1) / (m + 1 : ℝ)) * ((z ^ k) ^ (m + 1)).re) =
              (r ^ (m + 1) / (m + 1 : ℝ)) *
                ∑ k ∈ Finset.Icc 1 p, ((p + 1 - k : ℕ) : ℝ) * ((z ^ (m + 1)) ^ k).re := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← pow_mul, mul_comm k (m + 1), pow_mul]
            ring
          rw [hcomm]
          have hmul := mul_le_mul_of_nonneg_left hfejer (by positivity : 0 ≤ r ^ (m + 1) / (m + 1 : ℝ))
          linarith
        have hle_sum := hasSum_le hle_term hlogp_hasSum hsum_hasSum
        have hneg : (∑ k ∈ Finset.Icc 1 p, ((p + 1 - k : ℕ) : ℝ) * (-Real.log ‖1 - (r : ℂ) * z ^ k‖)) =
            -(∑ k ∈ Finset.Icc 1 p, ((p + 1 - k : ℕ) : ℝ) * Real.log ‖1 - (r : ℂ) * z ^ k‖) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hneg] at hle_sum
        linarith
      -- Step E: bound -log r ≤ 2 / p
      have hlogr : -Real.log r ≤ 2 / (p : ℝ) := by
        rw [← Real.log_inv]
        have hr_inv : r⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
          simp only [r]
          field_simp [hp_pos.ne', hp1_pos.ne']
          ring
        have h1 : Real.log r⁻¹ ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)
        have h2 : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
          rw [div_le_div_iff₀ hp1_pos hp_pos]
          have : (2 : ℝ) ≤ p := by exact_mod_cast hp
          linarith
        linarith
      -- Combine Steps A-E
      have hfirst : ((p : ℝ) * (p + 1) / 2) * (-(1 / 2) * Real.log r) ≤ (p + 1 : ℝ) / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hlogr (by positivity : 0 ≤ (p : ℝ) * (p + 1) / 4)
        have h1 : ((p : ℝ) * (p + 1) / 4) * (2 / (p : ℝ)) = (p + 1 : ℝ) / 2 := by
          field_simp [hp_pos.ne']
          ring
        linarith
      rw [hsum_c] at hsum_A
      linarith
    -- Exponentiate hlog_sum
    have hprod_pos : ∀ k ∈ Finset.Icc 1 p, 0 < ‖1 - z ^ k‖ := fun k hk ↦
      norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (hzero k hk)))
    have hlog_prod : Real.log (∏ k ∈ Finset.Icc 1 p, ‖1 - z ^ k‖ ^ (p + 1 - k)) =
        ∑ k ∈ Finset.Icc 1 p, ((p + 1 - k : ℕ) : ℝ) * Real.log ‖1 - z ^ k‖ := by
      rw [Real.log_prod (fun k hk ↦ pow_ne_zero _ (hprod_pos k hk).ne')]
      refine Finset.sum_congr rfl fun k _ ↦ Real.log_pow _ _
    have hprod_all_pos : 0 < ∏ k ∈ Finset.Icc 1 p, ‖1 - z ^ k‖ ^ (p + 1 - k) :=
      Finset.prod_pos fun k hk ↦ pow_pos (hprod_pos k hk) _
    rw [← Real.exp_log hprod_all_pos, hlog_prod]
    exact Real.exp_le_exp.mpr hlog_sum

/-! ### Part 3: Building the monotone sequence `a : Fin n → ℕ` -/

/-- Build the sorted list with `rem` copies of `1` followed by `p + 1 - k` copies of `k`
for `k = 1, ..., p`. -/
private def fejerList (p rem : ℕ) : List ℕ :=
  List.replicate rem 1 ++
    (List.range p).flatMap (fun j => List.replicate (p - j) (j + 1))

private lemma fejerList_length (p rem : ℕ) :
    (fejerList p rem).length = rem + p * (p + 1) / 2 := by
  simp only [fejerList, List.length_append, List.length_replicate, List.length_flatMap]
  congr 1
  have h2 : 2 * ((List.range p).map (fun j => p - j)).sum = p * (p + 1) := by
    clear rem
    induction p with
    | zero => simp
    | succ q ih =>
        rw [List.range_succ, List.map_append, List.sum_append]
        have hsub : ((List.range q).map (fun j => q + 1 - j)).sum =
            ((List.range q).map (fun j => q - j)).sum + q := by
          have h1 : ∀ j ∈ List.range q, q + 1 - j = (q - j) + 1 := by
            intro j hj; rw [List.mem_range] at hj; omega
          rw [List.map_congr_left h1]
          have haux : ∀ l : List ℕ, (l.map (fun j => (q - j) + 1)).sum =
              (l.map (fun j => q - j)).sum + l.length := by
            intro l
            induction l with
            | nil => simp
            | cons x xs ihs => simp [ihs]; omega
          rw [haux, List.length_range]
        rw [hsub]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_sub_cancel_left,
          add_zero]
        nlinarith
  omega

private lemma fejerList_mem_ge_one (p rem : ℕ) : ∀ x ∈ fejerList p rem, 1 ≤ x := by
  intro x hx
  simp only [fejerList, List.mem_append, List.mem_replicate, List.mem_flatMap,
    List.mem_range] at hx
  rcases hx with ⟨_, rfl⟩ | ⟨j, _, _, rfl⟩ <;> omega

private lemma fejerList_pairwise_le (p rem : ℕ) : (fejerList p rem).Pairwise (· ≤ ·) := by
  simp only [fejerList]
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · rw [List.pairwise_flatMap]
    refine ⟨fun j _ => List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    refine List.pairwise_lt_range.imp fun {a b} hab => ?_
    intro x hx y hy
    simp only [List.mem_replicate] at hx hy
    omega
  · intro x hx y hy
    simp only [List.mem_replicate, List.mem_flatMap, List.mem_range] at hx hy
    rcases hy with ⟨j, _, _, rfl⟩
    omega

private lemma list_prod_flatMap {α : Type*} (l : List α) (g : α → List ℝ) :
    (l.flatMap g).prod = (l.map (fun x => (g x).prod)).prod := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.prod_append, ih]

private lemma list_prod_map_range (p : ℕ) (g : ℕ → ℝ) :
    ((List.range p).map g).prod = ∏ j ∈ Finset.range p, g j := by
  induction p with
  | zero => simp
  | succ q ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
      simp

private lemma fejerList_prod_norm (p rem : ℕ) (z : ℂ) :
    ((fejerList p rem).map (fun k => ‖1 - z ^ k‖)).prod =
      ‖1 - z‖ ^ rem * ∏ k ∈ Finset.Icc 1 p, ‖1 - z ^ k‖ ^ (p + 1 - k) := by
  simp only [fejerList, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
    pow_one]
  congr 1
  rw [List.map_flatMap, list_prod_flatMap]
  have h1 : ∀ j : ℕ, ((List.replicate (p - j) (j + 1)).map (fun k => ‖1 - z ^ k‖)).prod =
      ‖1 - z ^ (j + 1)‖ ^ (p - j) := by
    intro j; simp
  simp_rw [h1]
  rw [list_prod_map_range]
  refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · intro a _ b _ hab; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨k - 1, by rw [Finset.mem_range]; omega, by omega⟩
  · intro j _; congr 1; omega

private lemma f_le_exp_atkinson {n : ℕ} (hn : 6 ≤ n) :
    f n ≤ Real.exp (6 * Real.sqrt n * Real.log n) := by
  let p : ℕ := Nat.sqrt (2 * n) - 1
  have hp_ge2 : 2 ≤ p := by
    have h1 : 3 ≤ Nat.sqrt (2 * n) := by
      rw [Nat.le_sqrt]; omega
    omega
  have htri_le : p * (p + 1) / 2 ≤ n := by
    have hsq : (p + 1) ^ 2 ≤ 2 * n := by
      have : p + 1 = Nat.sqrt (2 * n) := by
        have : 1 ≤ Nat.sqrt (2 * n) := by rw [Nat.le_sqrt]; omega
        omega
      rw [this, sq]
      exact Nat.sqrt_le (2 * n)
    have h1 : p * (p + 1) ≤ (p + 1) * (p + 1) := Nat.mul_le_mul_right _ (Nat.le_succ p)
    have h2 : (p + 1) * (p + 1) ≤ 2 * n := by simpa [sq] using hsq
    omega
  let rem : ℕ := n - p * (p + 1) / 2
  have hlen : (fejerList p rem).length = n := by
    rw [fejerList_length]; omega
  let a : Fin n → ℕ := fun i => (fejerList p rem)[i.1]'(by rw [hlen]; exact i.2)
  have ha_ge1 : ∀ i, 1 ≤ a i := fun i =>
    fejerList_mem_ge_one p rem _ (List.getElem_mem _)
  have ha_mono : Monotone a := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (fejerList_pairwise_le p rem) i.1 j.1
        (by rw [hlen]; exact i.2) (by rw [hlen]; exact j.2) hlt
  -- Bound supNorm a ≤ exp (6 * sqrt n * log n)
  have hrem_le : rem ≤ 2 * p + 2 := by
    have hgt : 2 * n < (p + 2) * (p + 2) := by
      have : p + 2 = Nat.sqrt (2 * n) + 1 := by
        have : 1 ≤ Nat.sqrt (2 * n) := by rw [Nat.le_sqrt]; omega
        omega
      rw [this]
      exact Nat.lt_succ_sqrt (2 * n)
    have h2 : 2 * (p * (p + 1) / 2) = p * (p + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self p).two_dvd
    have hrem_add : rem + p * (p + 1) / 2 = n := Nat.sub_add_cancel htri_le
    nlinarith
  have hp_le_sqrt : (p : ℝ) + 1 ≤ Real.sqrt (2 * (n : ℝ)) := by
    have h1 : (p + 1) * (p + 1) ≤ 2 * n := by
      have : p + 1 = Nat.sqrt (2 * n) := by
        have : 1 ≤ Nat.sqrt (2 * n) := by rw [Nat.le_sqrt]; omega
        omega
      rw [this]
      exact Nat.sqrt_le (2 * n)
    have h2 : ((p : ℝ) + 1) ^ 2 ≤ 2 * (n : ℝ) := by
      have : ((p + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 * n : ℕ) : ℝ) := by
        exact_mod_cast (by simpa [sq] using h1 : (p + 1) ^ 2 ≤ 2 * n)
      simpa using this
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ p + 1)]
    exact Real.sqrt_le_sqrt h2
  have hp_le_n : (p : ℝ) ≤ n := by
    have : p + 1 ≤ 2 * n := by
      have : p + 1 ≤ (p + 1) * (p + 1) := Nat.le_mul_self _
      have hsq : (p + 1) * (p + 1) ≤ 2 * n := by
        have : p + 1 = Nat.sqrt (2 * n) := by
          have : 1 ≤ Nat.sqrt (2 * n) := by rw [Nat.le_sqrt]; omega
          omega
        rw [this]
        exact Nat.sqrt_le (2 * n)
      omega
    have : p ≤ n := by
      have hsq : p * p ≤ 2 * n := by
        have h1 : p ≤ Nat.sqrt (2 * n) := Nat.sub_le _ _
        exact (Nat.mul_le_mul h1 h1).trans (Nat.sqrt_le (2 * n))
      nlinarith
    exact_mod_cast this
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h2 : (6 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) this
  have hexp_bound : (rem : ℝ) * Real.log 2 + ((p + 1 : ℝ) / 2) * (1 + Real.log p) ≤
      6 * Real.sqrt n * Real.log n := by
    have hrem_r : (rem : ℝ) ≤ 2 * ((p : ℝ) + 1) := by exact_mod_cast hrem_le
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hp_le_n
    have hsqrt2 : Real.sqrt (2 * (n : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_iff]; norm_num
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have hp1_le : (p : ℝ) + 1 ≤ 2 * Real.sqrt (n : ℝ) := hp_le_sqrt.trans hsqrt2
    have hterm1 : (rem : ℝ) * Real.log 2 ≤ 2 * ((p : ℝ) + 1) * Real.log (n : ℝ) := by
      calc (rem : ℝ) * Real.log 2 ≤ (2 * ((p : ℝ) + 1)) * 1 :=
            mul_le_mul hrem_r hlog2_le1 (Real.log_nonneg (by norm_num)) (by positivity)
        _ ≤ (2 * ((p : ℝ) + 1)) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_left hlogn_ge1 (by positivity)
    have hterm2 : ((p + 1 : ℝ) / 2) * (1 + Real.log p) ≤ ((p : ℝ) + 1) * Real.log (n : ℝ) := by
      nlinarith
    have hsum : (rem : ℝ) * Real.log 2 + ((p + 1 : ℝ) / 2) * (1 + Real.log p) ≤
        3 * ((p : ℝ) + 1) * Real.log (n : ℝ) := by linarith
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hsup_le : supNorm a ≤ Real.exp (6 * Real.sqrt n * Real.log n) := by
    refine csSup_le ⟨_, 1, by simp, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    have hprod_eq : ‖∏ i : Fin n, (1 - z ^ a i)‖ =
        ((fejerList p rem).map (fun k => ‖1 - z ^ k‖)).prod := by
      rw [norm_prod]
      have hfin : (∏ i : Fin n, ‖1 - z ^ a i‖) =
          (List.ofFn (fun i : Fin n => ‖1 - z ^ a i‖)).prod := (List.prod_ofFn).symm
      rw [hfin]
      congr 1
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      simp [a]
    dsimp only
    rw [hprod_eq, fejerList_prod_norm]
    have h1z : ‖1 - z‖ ^ rem ≤ Real.exp ((rem : ℝ) * Real.log 2) := by
      have hle2 : ‖1 - z‖ ≤ 2 := by
        calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
          _ = 2 := by rw [hz]; norm_num
      calc ‖1 - z‖ ^ rem ≤ (2 : ℝ) ^ rem := pow_le_pow_left₀ (norm_nonneg _) hle2 rem
        _ = Real.exp ((rem : ℝ) * Real.log 2) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
              Real.rpow_natCast]
    calc ‖1 - z‖ ^ rem * ∏ k ∈ Finset.Icc 1 p, ‖1 - z ^ k‖ ^ (p + 1 - k)
        ≤ Real.exp ((rem : ℝ) * Real.log 2) *
            Real.exp (((p + 1 : ℝ) / 2) * (1 + Real.log p)) :=
          mul_le_mul h1z (fejer_prod_le hp_ge2 hz) (Finset.prod_nonneg fun _ _ => by positivity)
            (Real.exp_pos _).le
      _ = Real.exp ((rem : ℝ) * Real.log 2 + ((p + 1 : ℝ) / 2) * (1 + Real.log p)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (6 * Real.sqrt n * Real.log n) := Real.exp_le_exp.mpr hexp_bound
  exact (csInf_le (bddBelow_fSet n) ⟨a, ha_ge1, ha_mono, rfl⟩).trans hsup_le

/-! ### Part 4: Main Theorems -/

/--
Atkinson [At61] proved that $\log f(n) \ll n^{1/2} \log n$.
-/
theorem erdos_256.variants.atkinson :
    (fun n ↦ log (f n)) ≪ (fun n ↦ (n : ℝ) ^ (1 / 2 : ℝ) * log n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨6, ?_⟩
  filter_upwards [eventually_ge_atTop 6] with n hn
  have h1 : 1 ≤ f n := one_le_f n
  have hf_pos : 0 < f n := lt_of_lt_of_le zero_lt_one h1
  have hlog_nonneg : 0 ≤ Real.log (f n) := Real.log_nonneg h1
  have hlog_le : Real.log (f n) ≤ 6 * Real.sqrt n * Real.log n := by
    calc Real.log (f n) ≤ Real.log (Real.exp (6 * Real.sqrt n * Real.log n)) :=
          Real.log_le_log hf_pos (f_le_exp_atkinson hn)
      _ = 6 * Real.sqrt n * Real.log n := Real.log_exp _
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_eq_abs, abs_of_nonneg hlog_nonneg, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← Real.sqrt_eq_rpow]
  linarith

/--
Erdős and Szekeres [ErSz59] proved that $\lim_{n\to\infty} f(n)^{1/n} = 1$.
-/
theorem erdos_256.variants.nthRoot_tendsto :
    Tendsto (fun n : ℕ ↦ f n ^ (1 / (n : ℝ))) atTop (nhds 1) := by
  have hlog_div_zero : Tendsto (fun n : ℕ ↦ Real.log (f n) / (n : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero' (g := fun n : ℕ ↦ 6 * Real.sqrt n * Real.log n / (n : ℝ)) ?_ ?_ ?_
    · exact Eventually.of_forall fun n => div_nonneg (Real.log_nonneg (one_le_f n)) (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 6] with n hn
      have h1 : Real.log (f n) ≤ 6 * Real.sqrt n * Real.log n := by
        calc Real.log (f n) ≤ Real.log (Real.exp (6 * Real.sqrt n * Real.log n)) :=
              Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_f n)) (f_le_exp_atkinson hn)
          _ = 6 * Real.sqrt n * Real.log n := Real.log_exp _
      exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg n)
    · -- 6 * sqrt n * log n / n = 6 * log n / sqrt n → 0
      have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have hlog_o : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hsub : Tendsto (fun n : ℕ ↦ 12 * (Real.log (Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ)))
          atTop (nhds 0) := by
        simpa using (hlog_o.comp hsqrt_top).const_mul 12
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hlog_sq : Real.log (Real.sqrt (n : ℝ)) = Real.log (n : ℝ) / 2 := by
        rw [Real.log_sqrt hn_pos.le]
      have hsq_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      rw [hlog_sq]
      field_simp [hn_pos.ne', hsq_pos.ne']
      rw [hsq_sq]
      ring
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (Real.log (f n) / (n : ℝ))) atTop (nhds 1) := by
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hlog_div_zero
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hf_pos : 0 < f n := lt_of_lt_of_le zero_lt_one (one_le_f n)
  rw [Real.rpow_def_of_pos hf_pos, mul_one_div]

end Erdos256
