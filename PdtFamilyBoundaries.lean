module
public import PdtMorphic
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section
/-
PdtFamilyBoundaries — general-n boundaries of the golden family x^n = x + 1.

For each n ≥ 2 the Selmer trinomial X^n − X − 1 (irreducible for every
n ≥ 2: Selmer, Math. Scand. 4 (1956) 287–302, in Mathlib as
`Polynomial.X_pow_sub_X_sub_one_irreducible_rat`) has a unique real root
r_n > 1, strictly decreasing in n: r_2 = φ (golden ratio), r_3 = ρ
(plastic number), r_4, r_5, …  This module proves the family-level
boundary statements:

* `family_root_exists_unique` / `family_root_strict_anti` — existence,
  uniqueness, and strict decrease of r_n.
* `family_morphic_boundary` — r_n is morphic (Aarts–Fokkink–Kruijtzer
  2001) iff n ≤ 3.
* `no_primitive_cube_root` — THE SHARED LEMMA: for any n, no root of
  X^n − X − 1 satisfies z² + z + 1 = 0 (z³ = 1 and every residue of n
  mod 3 is impossible).  It supplies the obstruction in the circle
  exclusion below (the circle geometry supplies the reduction), and up
  to the substitution z^n = z + 1 it is Mathlib's public
  `Polynomial.X_pow_sub_X_sub_one_irreducible_aux` — the first step of
  Mathlib's Selmer proof, hence of the morphic classification — restated
  in the family's vocabulary (`selmer_aux_of_shared` derives Mathlib's
  form from it in one line).  One lemma beneath both boundaries; uniform
  in n, so it fixes neither boundary's location.
* `no_unit_circle_root` — X^n − X − 1 has no complex root of modulus 1,
  for any n: |z| = |z+1| = 1 forces z² + z + 1 = 0, and the shared lemma
  forbids it (an explicit corollary).
* `family_le_mahlerMeasure` — r_n ≤ M(X^n − X − 1), by the monic
  root-product (Jensen) form of the Mahler measure.
* `family_measure_eq_iff_pisot` — M(X^n − X − 1) = r_n iff every complex
  root other than r_n lies strictly inside the unit circle: the
  measure-language form of "r_n is a Pisot number", exact because the
  family never has unimodular roots (Selmer irreducibility + the circle
  exclusion above).
* `siegel_conditional_closure` — IF the plastic number is the smallest
  Pisot number (Siegel, Duke Math. J. 11 (1944) 597–602 — entering ONLY
  as the explicit hypothesis `siegel`, not proved here), THEN
  r_n < M(X^n − X − 1) for every n ≥ 4.
* `Q_lt_psi` — the quartic root lies strictly below ψ (ψ⁴ = ψ³ + 1), the
  Mahler measure of the n = 4 member.
* `b3_pisot_not_morphic` / `psi_pisot_not_morphic` — THE SEPARATION
  WITNESSES: the two boundaries share the lemma but localize by
  different routes (an angle for Pisot, a degree for morphic), and the
  classes are in fact separable inside the sister family
  x^m − x^(m−1) − 1 itself: b₃ (b³ = b² + 1) and ψ (ψ⁴ = ψ³ + 1) are
  each Pisot (every other complex root strictly inside the unit circle)
  and NOT morphic — Pisot units below φ that are not morphic, not merely
  Pisot ≠ morphic as classes (which any integer ≥ 2 already shows).
  Fixed-degree conjugate-modulus computations; no Siegel.
* `Q_not_pisot` — THE DEGREE-4 SEPARATION: the golden quartic root Q
  (q⁴ = q + 1) is NOT Pisot — some root of x⁴ = x + 1 other than q has
  modulus > 1 (every non-real root does: `quartic_conj_norm_gt_one`, by
  the conjugate-modulus reduction).  With `psi_pisot_not_morphic` and
  `Q_lt_psi`: Q and ψ are both algebraic units with constant term of
  modulus one (unit-ness is elementary and not a compared statement:
  Q⁻¹ = Q³ − 1, ψ⁻¹ = ψ³ − ψ²), yet Q is not Pisot and ψ is, so the unit
  condition alone does not locate the Pisot boundary.  Since
  x⁴ − x³ − 1 is the image of x⁴ − x − 1 under x ↦ −1/x, the Pisot half
  of `psi_pisot_not_morphic` and `Q_not_pisot` are reciprocal images of
  one root count (one root of x⁴ − x − 1 inside, three outside); they
  are stated separately for the two families' sakes, not as independent
  evidence.

Siegel's minimality theorem is the only classical input that appears as a
hypothesis; every other statement is kernel-checked unconditionally.
-/

namespace PDT
namespace FamilyBoundaries

open Polynomial Morphic ComplexConjugate

/-! ### Order helper: `x ↦ x^n − x` is strictly increasing on `[1, ∞)` -/

lemma pow_sub_self_strictMono {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} (hx : 1 ≤ x)
    (hxy : x < y) : x ^ n - x < y ^ n - y := by
  have hy : 1 ≤ y := le_of_lt (lt_of_le_of_lt hx hxy)
  have hgeom := geom_sum₂_mul y x n
  have hterm : ∀ i ∈ Finset.range n, (1 : ℝ) ≤ y ^ i * x ^ (n - 1 - i) := by
    intro i _
    have h1 : (1 : ℝ) ≤ y ^ i := one_le_pow₀ hy
    have h2 : (1 : ℝ) ≤ x ^ (n - 1 - i) := one_le_pow₀ hx
    nlinarith
  have hsum : (n : ℝ) ≤ ∑ i ∈ Finset.range n, y ^ i * x ^ (n - 1 - i) := by
    have h := Finset.sum_le_sum hterm
    simpa using h
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < y - x := sub_pos.mpr hxy
  have hkey : 2 * (y - x) ≤
      (∑ i ∈ Finset.range n, y ^ i * x ^ (n - 1 - i)) * (y - x) :=
    mul_le_mul_of_nonneg_right (le_trans h2n hsum) (le_of_lt hpos)
  linarith [hkey, hgeom]

/-! ### The family root r_n: existence, uniqueness, strict decrease -/

/-- `x^n = x + 1` has a real root above `1` (IVT on `[1, 2]`). -/
theorem family_root_exists {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : ℝ, 1 < x ∧ x ^ n = x + 1 := by
  have hc : ContinuousOn (fun y : ℝ => y ^ n - y - 1) (Set.Icc 1 2) := by fun_prop
  have h4 : (4 : ℝ) ≤ 2 ^ n := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
  have hmem : (0 : ℝ) ∈ Set.Icc ((1 : ℝ) ^ n - 1 - 1) ((2 : ℝ) ^ n - 2 - 1) := by
    rw [Set.mem_Icc]
    refine ⟨by norm_num, by linarith⟩
  obtain ⟨x, hmemx, hx⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc hmem
  simp only at hx
  refine ⟨x, ?_, by linarith⟩
  rcases lt_or_eq_of_le hmemx.1 with h | h
  · exact h
  · rw [← h] at hx; norm_num at hx

/-- **Existence and uniqueness of the family root**: for every `n ≥ 2`
there is exactly one real `r > 1` with `r^n = r + 1`. -/
theorem family_root_exists_unique {n : ℕ} (hn : 2 ≤ n) :
    ∃! r : ℝ, 1 < r ∧ r ^ n = r + 1 := by
  obtain ⟨r, hr1, hrn⟩ := family_root_exists hn
  refine ⟨r, ⟨hr1, hrn⟩, ?_⟩
  rintro s ⟨hs1, hsn⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hmono := pow_sub_self_strictMono hn hs1.le h
    linarith
  · have hmono := pow_sub_self_strictMono hn hr1.le h
    linarith

/-- **Strict decrease of the family root**: the root of `x^(n+1) = x + 1`
lies strictly below the root of `x^n = x + 1`. -/
theorem family_root_strict_anti {n : ℕ} (hn : 2 ≤ n) {r s : ℝ} (hr1 : 1 < r)
    (hr : r ^ n = r + 1) (hs1 : 1 < s) (hs : s ^ (n + 1) = s + 1) : s < r := by
  have hlt : s ^ n < s ^ (n + 1) := pow_lt_pow_right₀ hs1 (Nat.lt_succ_self n)
  by_contra hcon
  push Not at hcon
  rcases eq_or_lt_of_le hcon with heq | hlt2
  · rw [heq] at hr
    linarith
  · have hmono := pow_sub_self_strictMono hn hr1.le hlt2
    linarith

/-! ### Numerical brackets -/

lemma golden_lb : (3 / 2 : ℝ) < Real.goldenRatio := by
  have h1 := Real.one_lt_goldenRatio
  have h2 := Real.goldenRatio_sq
  by_contra hc
  push Not at hc
  nlinarith

lemma plastic_lb : (132 / 100 : ℝ) < plasticNumber := by
  have h1 := one_lt_plasticNumber
  have h3 := plasticNumber_cubic
  by_contra hc
  push Not at hc
  have h2 : plasticNumber ^ 2 ≤ (132 / 100) * plasticNumber := by nlinarith
  have h4 : plasticNumber ^ 3 ≤ (132 / 100) * plasticNumber ^ 2 := by
    nlinarith [sq_nonneg plasticNumber]
  linarith

/-- Descent: for `n ≥ 4` the family root drops below `1.23` (from
`q^4 ≤ q^n = q + 1`). -/
lemma family_descent {n : ℕ} (hn : 4 ≤ n) {q : ℝ} (hq1 : 1 < q)
    (hq : q ^ n = q + 1) : q < 123 / 100 := by
  have h4 : q ^ 4 ≤ q + 1 := by
    calc q ^ 4 ≤ q ^ n := pow_le_pow_right₀ hq1.le hn
    _ = q + 1 := hq
  by_contra hc
  push Not at hc
  have h7 : (123 / 100 : ℝ) * q ≤ q ^ 2 := by nlinarith
  have h6 : (123 / 100 : ℝ) * q ^ 2 ≤ q ^ 3 := by nlinarith
  have h5 : (123 / 100 : ℝ) * q ^ 3 ≤ q ^ 4 := by nlinarith
  linarith

/-- For `n ≥ 4` the family root lies strictly below the plastic number. -/
lemma family_lt_plastic {n : ℕ} (hn : 4 ≤ n) {q : ℝ} (hq1 : 1 < q)
    (hq : q ^ n = q + 1) : q < plasticNumber :=
  lt_trans (family_descent hn hq1 hq) (lt_trans (by norm_num) plastic_lb)

/-! ### The morphic boundary -/

/-- **The morphic boundary of the golden family**: for `n ≥ 2` and real
`q > 1` with `q^n = q + 1`, `q` is morphic (Aarts–Fokkink–Kruijtzer 2001)
iff `n ≤ 3`.  Forward: the AFK classification forces `q ∈ {φ, ρ}`, but
for `n ≥ 4` descent gives `q < 1.23 < min (φ, ρ)`.  Reverse: `n = 2, 3`
are the golden and plastic witnesses via uniqueness of the root. -/
theorem family_morphic_boundary {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq1 : 1 < q)
    (hq : q ^ n = q + 1) : IsMorphic q ↔ n ≤ 3 := by
  constructor
  · intro hm
    by_contra hcon
    push Not at hcon
    have hn4 : 4 ≤ n := hcon
    have hlt := family_descent hn4 hq1 hq
    rcases (morphic_iff q).mp hm with rfl | rfl
    · linarith [golden_lb]
    · linarith [plastic_lb]
  · intro h3
    interval_cases n
    · exact (morphic_iff q).mpr (Or.inl (eq_goldenRatio_of_sq hq1 hq))
    · exact (morphic_iff q).mpr (Or.inr (eq_plasticNumber_of_cubic hq1 hq))

/-! ### The shared lemma: no primitive cube root of unity is a family root -/

/-- **The shared lemma**: for every `n`, no complex root of `X^n − X − 1`
is a primitive cube root of unity — from `z^n = z + 1`, `z² + z + 1 ≠ 0`.
Proof: `z² + z + 1 = 0` gives `z³ = 1`, and each residue of `n` mod 3
makes `z^n = z + 1` impossible.

This single statement is the family-specific core on BOTH sides of the
boundary at `n = 3`.  (a) It supplies the obstruction in the circle
exclusion `no_unit_circle_root`, derived from it below (the circle
geometry supplies the reduction to `z² + z + 1 = 0`).  (b) Up to the
substitution `z^n = z + 1` — under which `z^n + z² = 0 ⟺ z² + z + 1 = 0`
— it is Mathlib's public `Polynomial.X_pow_sub_X_sub_one_irreducible_aux`
(in `Mathlib/RingTheory/Polynomial/Selmer.lean`, which derives `z ^ 3 = 1`
and case-splits on `n % 3` before feeding Ljunggren's unit-trinomial
criterion) restated in the family's own vocabulary and re-proved so that
the circle exclusion can be derived from it as an explicit corollary;
`selmer_aux_of_shared` below recovers Mathlib's form from it in one line.
Selmer's theorem is consumed from Mathlib, not re-proved here; this lemma
is compared as the named shared core, not as new mathematics.  The lemma
is uniform in `n`, so it fixes no boundary by itself: each side localizes
by its own route. -/
theorem no_primitive_cube_root (n : ℕ) (z : ℂ) (hz : z ^ n = z + 1) :
    z ^ 2 + z + 1 ≠ 0 := by
  intro hquad
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hquad
    norm_num at hquad
  have hcube : z ^ 3 = 1 := by linear_combination (z - 1) * hquad
  have key : z ^ n = 1 ∨ z ^ n = z ∨ z ^ n = z ^ 2 := by
    rw [← Nat.mod_add_div n 3, pow_add, pow_mul, hcube, one_pow, mul_one]
    have h3 : n % 3 < 3 := Nat.mod_lt n zero_lt_three
    interval_cases n % 3 <;>
    simp only [pow_zero, pow_one, or_true, true_or]
  rcases key with hk | hk | hk
  · rw [hk] at hz
    exact hz0 (by linear_combination -hz)
  · rw [hk] at hz
    simp at hz
  · rw [hk] at hz
    have hzm : z = -1 := by linear_combination (hquad - hz) / 2
    rw [hzm] at hquad
    norm_num at hquad

/-- Mathlib's `Polynomial.X_pow_sub_X_sub_one_irreducible_aux` statement,
recovered from the shared lemma in one line: under `z^n = z + 1`,
`z^n + z² = 0` is `z² + z + 1 = 0`. -/
theorem selmer_aux_of_shared (n : ℕ) (z : ℂ) :
    ¬ (z ^ n = z + 1 ∧ z ^ n + z ^ 2 = 0) := fun h =>
  no_primitive_cube_root n z h.1 (by linear_combination h.2 - h.1)

/-! ### No roots on the unit circle (the ω-argument) -/

/-- **Circle exclusion for the whole family**: `X^n − X − 1` has no
complex root of modulus 1, for any `n`.  From `|z| = |z + 1| = 1` the
conjugate identities force `z² + z + 1 = 0`, which the shared lemma
`no_primitive_cube_root` forbids.  (Corollary of the shared lemma: the
circle geometry supplies the reduction, the lemma supplies the
obstruction.) -/
theorem no_unit_circle_root (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    z ^ n ≠ z + 1 := by
  intro heq
  have hz1 : ‖z + 1‖ = 1 := by
    rw [← heq, norm_pow, hz, one_pow]
  have hns : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz]; norm_num
  have hns1 : Complex.normSq (z + 1) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz1]; norm_num
  have h1 : z * conj z = 1 := by
    rw [Complex.mul_conj, hns, Complex.ofReal_one]
  have h2 : (z + 1) * (conj z + 1) = 1 := by
    have hc : conj (z + 1) = conj z + 1 := by simp
    rw [← hc, Complex.mul_conj, hns1, Complex.ofReal_one]
  have hcz : conj z = -z - 1 := by linear_combination h2 - h1
  have hquad : z ^ 2 + z + 1 = 0 := by linear_combination z * hcz - h1
  exact no_primitive_cube_root n z heq hquad

/-! ### Mahler-measure bookkeeping for the family -/

lemma selmer_map_C (n : ℕ) :
    (X ^ n - X - 1 : ℚ[X]).map (algebraMap ℚ ℂ) = (X ^ n - X - 1 : ℂ[X]) := by
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one]

lemma selmer_monic_C {n : ℕ} (hn : 2 ≤ n) : (X ^ n - X - 1 : ℂ[X]).Monic := by
  have h := (selmer_monic (show 1 < n by omega)).map (algebraMap ℤ ℂ)
  rwa [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one] at h

lemma selmer_mem_roots {n : ℕ} (hn : 2 ≤ n) {z : ℂ} :
    z ∈ (X ^ n - X - 1 : ℂ[X]).roots ↔ z ^ n = z + 1 := by
  rw [mem_roots (selmer_monic_C hn).ne_zero, IsRoot.def]
  simp only [eval_sub, eval_pow, eval_X, eval_one]
  rw [sub_sub, sub_eq_zero]

/-- Selmer irreducibility over ℚ makes the complex roots simple. -/
lemma selmer_roots_nodup {n : ℕ} (hn : 2 ≤ n) :
    (X ^ n - X - 1 : ℂ[X]).roots.Nodup := by
  have hirr : Irreducible (X ^ n - X - 1 : ℚ[X]) :=
    X_pow_sub_X_sub_one_irreducible_rat (show n ≠ 1 by omega)
  have hsep : ((X ^ n - X - 1 : ℚ[X]).map (algebraMap ℚ ℂ)).Separable :=
    hirr.separable.map
  rw [selmer_map_C n] at hsep
  exact nodup_roots hsep

/-! ### The general-n Mahler lower bound -/

/-- **The family root bounds the Mahler measure from below**: for `n ≥ 2`
and real `q > 1` with `q^n = q + 1`,
`q ≤ M(X^n − X − 1)` — by the monic root-product form: the measure is the
product of `max 1 ‖·‖` over all roots, one of which is `q`. -/
theorem family_le_mahlerMeasure {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq1 : 1 < q)
    (hq : q ^ n = q + 1) :
    q ≤ ((X ^ n - X - 1 : ℚ[X]).map (algebraMap ℚ ℂ)).mahlerMeasure := by
  rw [selmer_map_C n]
  have hqC : (q : ℂ) ^ n = (q : ℂ) + 1 := by exact_mod_cast hq
  have hroot : (q : ℂ) ∈ (X ^ n - X - 1 : ℂ[X]).roots := (selmer_mem_roots hn).mpr hqC
  have hsplit := Multiset.prod_map_erase (f := fun a : ℂ => max 1 ‖a‖) hroot
  have hrest : (1 : ℝ) ≤
      (((X ^ n - X - 1 : ℂ[X]).roots.erase (q : ℂ)).map (fun a => max 1 ‖a‖)).prod := by
    refine Multiset.one_le_prod ?_
    intro x hx
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
    exact le_max_left _ _
  have hnorm : max 1 ‖(q : ℂ)‖ = q := by
    rw [Complex.norm_of_nonneg (by linarith)]
    exact max_eq_right hq1.le
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (selmer_monic_C hn).leadingCoeff,
    norm_one, one_mul, ← hsplit, hnorm]
  exact le_mul_of_one_le_right (by linarith) hrest

/-! ### The measure-equality ⟺ Pisot equivalence -/

/-- **Measure equality is exactly the Pisot condition**: for `n ≥ 2` and
real `q > 1` with `q^n = q + 1`, `M(X^n − X − 1) = q` iff every complex
root other than `q` lies strictly inside the unit circle.  The forward
direction needs `no_unit_circle_root` (a modulus-1 root would be
invisible to the measure); the reverse uses Selmer irreducibility for
simple roots.  This theorem is the honest form of "the Mahler-measure
boundary restates the Pisot boundary". -/
theorem family_measure_eq_iff_pisot {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq1 : 1 < q)
    (hq : q ^ n = q + 1) :
    ((X ^ n - X - 1 : ℚ[X]).map (algebraMap ℚ ℂ)).mahlerMeasure = q ↔
      ∀ z : ℂ, z ^ n = z + 1 → z ≠ (q : ℂ) → ‖z‖ < 1 := by
  rw [selmer_map_C n]
  have hnodup := selmer_roots_nodup hn
  have hqC : (q : ℂ) ^ n = (q : ℂ) + 1 := by exact_mod_cast hq
  have hroot : (q : ℂ) ∈ (X ^ n - X - 1 : ℂ[X]).roots := (selmer_mem_roots hn).mpr hqC
  have hsplit := Multiset.prod_map_erase (f := fun a : ℂ => max 1 ‖a‖) hroot
  have hnorm : max 1 ‖(q : ℂ)‖ = q := by
    rw [Complex.norm_of_nonneg (by linarith)]
    exact max_eq_right hq1.le
  have hM : (X ^ n - X - 1 : ℂ[X]).mahlerMeasure
      = q * (((X ^ n - X - 1 : ℂ[X]).roots.erase (q : ℂ)).map
        (fun a => max 1 ‖a‖)).prod := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (selmer_monic_C hn).leadingCoeff,
      norm_one, one_mul, ← hsplit, hnorm]
  rw [hM]
  constructor
  · intro hMq z hzn hzq
    by_contra hcon
    push Not at hcon
    rcases eq_or_lt_of_le hcon with heq | hlt
    · exact no_unit_circle_root n z heq.symm hzn
    have hzroot : z ∈ (X ^ n - X - 1 : ℂ[X]).roots := (selmer_mem_roots hn).mpr hzn
    have hzerase : z ∈ (X ^ n - X - 1 : ℂ[X]).roots.erase (q : ℂ) :=
      hnodup.mem_erase_iff.mpr ⟨hzq, hzroot⟩
    have hsplit2 := Multiset.prod_map_erase (f := fun a : ℂ => max 1 ‖a‖) hzerase
    have hrest : (1 : ℝ) ≤ ((((X ^ n - X - 1 : ℂ[X]).roots.erase (q : ℂ)).erase z).map
        (fun a => max 1 ‖a‖)).prod := by
      refine Multiset.one_le_prod ?_
      intro x hx
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
      exact le_max_left _ _
    have hz1 : (1 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le hlt (le_max_right _ _)
    have hE : (1 : ℝ) < (((X ^ n - X - 1 : ℂ[X]).roots.erase (q : ℂ)).map
        (fun a => max 1 ‖a‖)).prod := by
      rw [← hsplit2]
      nlinarith [hrest, hz1]
    nlinarith [hMq, hE, hq1]
  · intro hall
    have hone : (((X ^ n - X - 1 : ℂ[X]).roots.erase (q : ℂ)).map
        (fun a => max 1 ‖a‖)).prod = 1 := by
      refine Multiset.prod_eq_one ?_
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
      obtain ⟨haq, haroot⟩ := hnodup.mem_erase_iff.mp ha
      exact max_eq_left (hall a ((selmer_mem_roots hn).mp haroot) haq).le
    rw [hone, mul_one]

/-! ### The Siegel-conditional strict excess -/

/-- **Siegel-conditional closure**: IF the plastic number is the smallest
Pisot number — Siegel's 1944 theorem, taken here as the explicit
hypothesis `siegel`, with "Pisot" spelled inline: a real algebraic
integer `x > 1` all of whose other complex conjugates (roots of
`minpoly ℤ x`) have modulus `< 1` — THEN for every `n ≥ 4` the family
root lies strictly below the Mahler measure: `r_n < M(X^n − X − 1)`.
Kernel-held pieces: the Jensen lower bound, the measure⟺Pisot
equivalence, Selmer's minimal-polynomial identification, and the descent
`r_n < ρ` for `n ≥ 4`.  Siegel's theorem itself is NOT proved here. -/
theorem siegel_conditional_closure
    (siegel : ∀ x : ℝ, 1 < x → IsIntegral ℤ x →
      (∀ z : ℂ, aeval z (minpoly ℤ x) = 0 → z ≠ (x : ℂ) → ‖z‖ < 1) →
      plasticNumber ≤ x) :
    ∀ n : ℕ, 4 ≤ n → ∀ q : ℝ, 1 < q → q ^ n = q + 1 →
      q < ((X ^ n - X - 1 : ℚ[X]).map (algebraMap ℚ ℂ)).mahlerMeasure := by
  intro n hn q hq1 hq
  have hn2 : 2 ≤ n := by omega
  have hle := family_le_mahlerMeasure hn2 hq1 hq
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    have hM : ((X ^ n - X - 1 : ℚ[X]).map (algebraMap ℚ ℂ)).mahlerMeasure = q := h.symm
    have hall := (family_measure_eq_iff_pisot hn2 hq1 hq).mp hM
    have haev : (aeval q) (X ^ n - X - 1 : ℤ[X]) = 0 := by
      simp only [map_sub, map_pow, aeval_X, map_one]
      rw [hq]; ring1
    have hint : IsIntegral ℤ q := ⟨_, selmer_monic (show 1 < n by omega), haev⟩
    have hmin : minpoly ℤ q = X ^ n - X - 1 :=
      minpoly_eq_selmer (show 1 < n by omega) hq
    have hple : plasticNumber ≤ q := by
      refine siegel q hq1 hint ?_
      intro z hzaev hzq
      rw [hmin] at hzaev
      have hzn : z ^ n = z + 1 := by
        simp only [map_sub, map_pow, aeval_X, map_one] at hzaev
        linear_combination hzaev
      exact hall z hzn hzq
    have hlt := family_lt_plastic hn hq1 hq
    linarith

/-! ### The quartic root sits below ψ -/

/-- The quartic family root (`q⁴ = q + 1`) lies strictly below `ψ`
(`ψ⁴ = ψ³ + 1`), the Mahler measure of the `n = 4` member: brackets
`q < 1.23 < 1.29 < ψ`. -/
theorem Q_lt_psi {q psi : ℝ} (hq1 : 1 < q) (hq : q ^ 4 = q + 1)
    (hpsi1 : 1 < psi) (hpsi : psi ^ 4 = psi ^ 3 + 1) : q < psi := by
  have hqb : q < 123 / 100 := family_descent (le_refl 4) hq1 hq
  have hpb : (129 / 100 : ℝ) < psi := by
    by_contra hc
    push Not at hc
    have h2 : psi ^ 2 ≤ (129 / 100) * psi := by nlinarith
    have h3 : psi ^ 3 ≤ (129 / 100) * psi ^ 2 := by nlinarith [sq_nonneg psi]
    have h4 : psi ^ 4 ≤ (129 / 100) * psi ^ 3 := by
      nlinarith [sq_nonneg psi, mul_pos (mul_pos (lt_trans one_pos hpsi1)
        (lt_trans one_pos hpsi1)) (lt_trans one_pos hpsi1)]
    linarith
  linarith

/-! ### The separation witnesses: Pisot but not morphic, at fixed degree

The two boundaries share the lemma `no_primitive_cube_root` but localize
by different routes (angle vs degree), and the classes are in fact
separable — two kernel-held witnesses from the sister family
`x^m − x^(m−1) − 1`: `b₃` (`b³ = b² + 1`, ≈ 1.4656) and `ψ`
(`ψ⁴ = ψ³ + 1`, ≈ 1.3803, the second-smallest Pisot number) are each
Pisot — every other complex root strictly inside the unit circle — and
NOT morphic.  Pisot-ness is a conjugate-modulus computation (the
`σ = z + z̄`, `s = z·z̄` reduction); non-morphic follows from the AFK
classification `morphic_iff` by exact algebra against `φ` and `ρ`. -/

/-- Bracket: the root of `x³ = x² + 1` above 1 lies below `3/2`. -/
lemma b3_lt_three_halves {b : ℝ} (hb1 : 1 < b) (hb : b ^ 3 = b ^ 2 + 1) :
    b < 3 / 2 := by
  by_contra hc
  push Not at hc
  have h2 : (3 / 2 : ℝ) * b ≤ b ^ 2 := by nlinarith
  have h3 : (3 / 2 : ℝ) * b ^ 2 ≤ b ^ 3 := by nlinarith [sq_nonneg b]
  nlinarith

/-- **Witness `b₃` — Pisot, not morphic.** For real `b > 1` with
`b³ = b² + 1`: every complex root of `x³ = x² + 1` other than `b` has
modulus `< 1` (the other two roots are a conjugate pair with
`|z|² = b² − b < 1`; a second real root is excluded by the negative
discriminant of the quadratic cofactor), and `b` is not morphic (the AFK
classification leaves only `φ` and `ρ`, and `b³ = b² + 1` forces `φ = 1`
against `φ² = φ + 1`, or `ρ² = ρ` against `ρ³ = ρ + 1`). -/
theorem b3_pisot_not_morphic {b : ℝ} (hb1 : 1 < b) (hb : b ^ 3 = b ^ 2 + 1) :
    (∀ z : ℂ, z ^ 3 = z ^ 2 + 1 → z ≠ (b : ℂ) → ‖z‖ < 1) ∧ ¬ IsMorphic b := by
  have hb15 := b3_lt_three_halves hb1 hb
  constructor
  · intro z hz hzb
    have hbC : (b : ℂ) ^ 3 = (b : ℂ) ^ 2 + 1 := by exact_mod_cast hb
    have hquad : z ^ 2 + ((b : ℂ) - 1) * z + ((b : ℂ) ^ 2 - (b : ℂ)) = 0 := by
      have hfac : (z - (b : ℂ)) *
          (z ^ 2 + ((b : ℂ) - 1) * z + ((b : ℂ) ^ 2 - (b : ℂ))) = 0 := by
        linear_combination hz - hbC
      rcases mul_eq_zero.mp hfac with h | h
      · exact absurd (sub_eq_zero.mp h) hzb
      · exact h
    have hquadc : conj z ^ 2 + ((b : ℂ) - 1) * conj z + ((b : ℂ) ^ 2 - (b : ℂ)) = 0 := by
      have h := congrArg conj hquad
      simpa [map_add, map_mul, map_sub, map_pow, map_one, Complex.conj_ofReal] using h
    have hdiff : (z - conj z) * (z + conj z + ((b : ℂ) - 1)) = 0 := by
      linear_combination hquad - hquadc
    have hnorm : ‖z‖ ^ 2 = Complex.normSq z := (Complex.normSq_eq_norm_sq z).symm
    rcases mul_eq_zero.mp hdiff with h | h
    · -- a real root other than `b`: impossible (negative discriminant)
      exfalso
      have hre : (z.re : ℂ) = z := Complex.conj_eq_iff_re.mp (sub_eq_zero.mp h).symm
      rw [← hre] at hquad
      have hq : z.re ^ 2 + (b - 1) * z.re + (b ^ 2 - b) = 0 := by exact_mod_cast hquad
      nlinarith [sq_nonneg (2 * z.re + b - 1),
        mul_pos (by linarith : (0 : ℝ) < 3 * b + 1) (sub_pos.mpr hb1)]
    · -- the conjugate pair: `z · z̄ = b² − b`
      have hprod : z * conj z = (((b ^ 2 - b : ℝ)) : ℂ) := by
        push_cast
        linear_combination z * h - hquad
      rw [Complex.mul_conj] at hprod
      have hs : Complex.normSq z = b ^ 2 - b := by exact_mod_cast hprod
      have hs1 : Complex.normSq z < 1 := by rw [hs]; nlinarith
      nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
  · intro hm
    rcases (morphic_iff b).mp hm with rfl | rfl
    · have h1 : Real.goldenRatio = 1 := by
        linear_combination hb - Real.goldenRatio * Real.goldenRatio_sq
      linarith [Real.one_lt_goldenRatio]
    · nlinarith [plasticNumber_cubic]

/-- Real roots of `x⁴ = x³ + 1` other than `ψ` lie in `(−1, 0)`, so
`x² < 1`: for `x ≥ 0` the cubic cofactor
`x³ + (ψ−1)x² + (ψ²−ψ)x + (ψ³−ψ²)` is strictly positive, and `x ≤ −1`
makes `x⁴ − x³ ≥ 2`. -/
lemma psi_real_root_sq_lt_one {psi x : ℝ} (hpsi1 : 1 < psi)
    (hpsi : psi ^ 4 = psi ^ 3 + 1) (hx : x ^ 4 = x ^ 3 + 1) (hxp : x ≠ psi) :
    x * x < 1 := by
  have hcub : x ^ 3 + (psi - 1) * x ^ 2 + (psi ^ 2 - psi) * x
      + (psi ^ 3 - psi ^ 2) = 0 := by
    have hfac : (x - psi) * (x ^ 3 + (psi - 1) * x ^ 2 + (psi ^ 2 - psi) * x
        + (psi ^ 3 - psi ^ 2)) = 0 := by
      linear_combination hx - hpsi
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hxp
    · exact h
  have hpos : 0 < psi := by linarith
  have hxneg : x < 0 := by
    by_contra hc
    push Not at hc
    nlinarith [pow_nonneg hc 3, mul_nonneg (sub_nonneg.mpr hpsi1.le) (sq_nonneg x),
      mul_nonneg (mul_nonneg hpos.le (sub_nonneg.mpr hpsi1.le)) hc,
      mul_pos (pow_pos hpos 2) (sub_pos.mpr hpsi1)]
  have hxgt : -1 < x := by
    by_contra hc
    push Not at hc
    have h2 : 1 ≤ x ^ 2 := by nlinarith
    have h3 : x ^ 3 ≤ -1 := by nlinarith
    have h4 : 1 ≤ x ^ 4 := by nlinarith
    linarith
  nlinarith

/-- **Witness `ψ` — Pisot, not morphic.** For real `ψ > 1` with
`ψ⁴ = ψ³ + 1` (the second-smallest Pisot number; the Mahler measure of
`x⁴ − x − 1`): every complex root of `x⁴ = x³ + 1` other than `ψ` has
modulus `< 1` — the negative real root lies in `(−1, 0)`, and for the
conjugate pair, reducing the quartic modulo `z² = σz − s` (`σ = z + z̄`,
`s = z·z̄ = |z|²`) yields two real identities whose consequence
`(1 − s)(s − s³ − σ²) = 0`, with `s = 1` excluded, forces
`σ² = s(1 − s²)`, hence `s < 1` — and `ψ` is not morphic (`ψ⁴ = ψ³ + 1`
forces `φ = 0` against `φ² = φ + 1`, or `ρ² = 2` and then `ρ = 1`
against `ρ³ = ρ + 1`). -/
theorem psi_pisot_not_morphic {psi : ℝ} (hpsi1 : 1 < psi)
    (hpsi : psi ^ 4 = psi ^ 3 + 1) :
    (∀ z : ℂ, z ^ 4 = z ^ 3 + 1 → z ≠ (psi : ℂ) → ‖z‖ < 1) ∧ ¬ IsMorphic psi := by
  constructor
  · intro z hz hzp
    have hnorm : ‖z‖ ^ 2 = Complex.normSq z := (Complex.normSq_eq_norm_sq z).symm
    suffices hs1 : Complex.normSq z < 1 by
      nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
    by_cases him : z.im = 0
    · -- the real root
      obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.mp (Complex.conj_eq_iff_im.mpr him)
      rw [Complex.normSq_ofReal]
      have hx : x ^ 4 = x ^ 3 + 1 := by exact_mod_cast hz
      have hxp : x ≠ psi := by exact_mod_cast hzp
      exact psi_real_root_sq_lt_one hpsi1 hpsi hx hxp
    · -- the conjugate pair: the `σ, s` reduction
      have hz0 : z ≠ 0 := by intro h; apply him; rw [h]; simp
      set σ : ℝ := 2 * z.re with hσ
      set s : ℝ := Complex.normSq z with hs
      have hspos : 0 < s := by rw [hs]; exact Complex.normSq_pos.mpr hz0
      have hsum : z + conj z = (σ : ℂ) := by rw [Complex.add_conj, hσ]
      have hprod : z * conj z = (s : ℂ) := by rw [Complex.mul_conj, hs]
      have hquad : z ^ 2 = (σ : ℂ) * z - (s : ℂ) := by rw [← hsum, ← hprod]; ring
      have hred3 : z ^ 3 = ((σ:ℂ)^2 - (s:ℂ)) * z - (σ:ℂ)*(s:ℂ) := by
        calc z ^ 3 = z * z ^ 2 := by ring
          _ = z * ((σ:ℂ) * z - (s:ℂ)) := by rw [hquad]
          _ = (σ:ℂ) * z^2 - (s:ℂ)*z := by ring
          _ = (σ:ℂ) * ((σ:ℂ) * z - (s:ℂ)) - (s:ℂ)*z := by rw [hquad]
          _ = ((σ:ℂ)^2 - (s:ℂ)) * z - (σ:ℂ)*(s:ℂ) := by ring
      have hred4 : z ^ 4 = ((σ:ℂ)^3 - 2*(s:ℂ)*(σ:ℂ)) * z + ((s:ℂ)^2 - (σ:ℂ)^2*(s:ℂ)) := by
        calc z ^ 4 = (z ^ 2) ^ 2 := by ring
          _ = ((σ:ℂ) * z - (s:ℂ)) ^ 2 := by rw [hquad]
          _ = (σ:ℂ)^2 * z^2 - 2*(σ:ℂ)*(s:ℂ)*z + (s:ℂ)^2 := by ring
          _ = (σ:ℂ)^2 * ((σ:ℂ) * z - (s:ℂ)) - 2*(σ:ℂ)*(s:ℂ)*z + (s:ℂ)^2 := by rw [hquad]
          _ = ((σ:ℂ)^3 - 2*(s:ℂ)*(σ:ℂ)) * z + ((s:ℂ)^2 - (σ:ℂ)^2*(s:ℂ)) := by ring
      have hAB : ((σ:ℂ)^3 - 2*(s:ℂ)*(σ:ℂ) - (σ:ℂ)^2 + (s:ℂ)) * z
          + ((s:ℂ)^2 - (σ:ℂ)^2*(s:ℂ) + (σ:ℂ)*(s:ℂ) - 1) = 0 := by
        linear_combination hz - hred4 + hred3
      have hABc : ((σ:ℂ)^3 - 2*(s:ℂ)*(σ:ℂ) - (σ:ℂ)^2 + (s:ℂ)) * conj z
          + ((s:ℂ)^2 - (σ:ℂ)^2*(s:ℂ) + (σ:ℂ)*(s:ℂ) - 1) = 0 := by
        have h := congrArg conj hAB
        simpa [map_add, map_mul, map_sub, map_pow, map_one, map_ofNat,
          Complex.conj_ofReal] using h
      have hne : z - conj z ≠ 0 := by
        rw [sub_ne_zero]; intro h; exact him (Complex.conj_eq_iff_im.mp h.symm)
      have hA : (σ:ℂ)^3 - 2*(s:ℂ)*(σ:ℂ) - (σ:ℂ)^2 + (s:ℂ) = 0 := by
        have hfac : ((σ:ℂ)^3 - 2*(s:ℂ)*(σ:ℂ) - (σ:ℂ)^2 + (s:ℂ)) * (z - conj z) = 0 := by
          linear_combination hAB - hABc
        rcases mul_eq_zero.mp hfac with h | h
        · exact h
        · exact absurd h hne
      have hB : (s:ℂ)^2 - (σ:ℂ)^2*(s:ℂ) + (σ:ℂ)*(s:ℂ) - 1 = 0 := by
        linear_combination hAB - z * hA
      have hEqA : σ^3 - 2*s*σ - σ^2 + s = 0 := by exact_mod_cast hA
      have hEqB : s^2 - σ^2*s + σ*s - 1 = 0 := by exact_mod_cast hB
      have hcert : (1 - s) * (s - s^3 - σ^2) = 0 := by
        linear_combination (s*σ - s^2*σ) * hEqA + (s^2 - s*σ^2 - s + σ^2) * hEqB
      have hs_ne : s ≠ 1 := by
        intro h1
        rw [h1] at hEqA hEqB
        have hσ01 : σ * (1 - σ) = 0 := by linear_combination hEqB
        rcases mul_eq_zero.mp hσ01 with h | h
        · rw [h] at hEqA; norm_num at hEqA
        · have hσ1 : σ = 1 := by linarith
          rw [hσ1] at hEqA; norm_num at hEqA
      have hσ2 : σ^2 = s * (1 - s^2) := by
        rcases mul_eq_zero.mp hcert with h | h
        · exact absurd (by linarith : s = 1) hs_ne
        · linear_combination -h
      have hs2 : s^2 ≤ 1 := by nlinarith [sq_nonneg σ, hσ2, hspos]
      have hsle : s ≤ 1 := by nlinarith
      exact lt_of_le_of_ne hsle hs_ne
  · intro hm
    rcases (morphic_iff psi).mp hm with rfl | rfl
    · have h0 : Real.goldenRatio = 0 := by
        linear_combination hpsi - (Real.goldenRatio ^ 2 + 1) * Real.goldenRatio_sq
      linarith [Real.one_lt_goldenRatio]
    · have h2 : plasticNumber ^ 2 = 2 := by
        linear_combination hpsi - (plasticNumber - 1) * plasticNumber_cubic
      have h1 : plasticNumber = 1 := by
        linear_combination plasticNumber_cubic - plasticNumber * h2
      linarith [one_lt_plasticNumber]

/-! ### The degree-4 separation: the golden quartic root is NOT Pisot -/

/-- **Every non-real quartic root lies outside the unit circle**
(conjugate-modulus argument, ported from PdtPisotBoundary.lean in
stalex444/pdt-lean at d66ffbe): every non-real root `w` of `x⁴ − x − 1`
has `‖w‖ > 1`.  Reduce `w⁴ = w + 1` modulo the Vieta quadratic
`w² = σw − s` (`σ = w + w̄`, `s = w·w̄`); the `{1, w}` coefficients give
`σ³ − 2sσ = 1` and `s² − σ²s = 1`, and `σ ≠ 0` (from the first), whence
`s > 1`. -/
theorem quartic_conj_norm_gt_one (w : ℂ) (hw : w ^ 4 = w + 1) (him : w.im ≠ 0) :
    1 < ‖w‖ := by
  have hw0 : w ≠ 0 := by intro h; apply him; rw [h]; simp
  set σ : ℝ := 2 * w.re with hσ
  set s : ℝ := Complex.normSq w with hs
  have hspos : 0 < s := by rw [hs]; exact Complex.normSq_pos.mpr hw0
  have hsum : w + conj w = (σ : ℂ) := by rw [Complex.add_conj, hσ]
  have hprod : w * conj w = (s : ℂ) := by rw [Complex.mul_conj, hs]
  have hquad : w ^ 2 = (σ : ℂ) * w - (s : ℂ) := by rw [← hsum, ← hprod]; ring
  have hred : w ^ 4 = ((σ:ℂ)^3 - 2*(s:ℂ)*(σ:ℂ)) * w + ((s:ℂ)^2 - (σ:ℂ)^2*(s:ℂ)) := by
    calc w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = ((σ:ℂ) * w - (s:ℂ)) ^ 2 := by rw [hquad]
      _ = (σ:ℂ)^2 * w^2 - 2*(σ:ℂ)*(s:ℂ)*w + (s:ℂ)^2 := by ring
      _ = (σ:ℂ)^2 * ((σ:ℂ) * w - (s:ℂ)) - 2*(σ:ℂ)*(s:ℂ)*w + (s:ℂ)^2 := by rw [hquad]
      _ = ((σ:ℂ)^3 - 2*(s:ℂ)*(σ:ℂ)) * w + ((s:ℂ)^2 - (σ:ℂ)^2*(s:ℂ)) := by ring
  have hAB : ((σ:ℂ)^3 - 2*(s:ℂ)*(σ:ℂ) - 1) * w + ((s:ℂ)^2 - (σ:ℂ)^2*(s:ℂ) - 1) = 0 := by
    linear_combination hw - hred
  have hABc : ((σ:ℂ)^3 - 2*(s:ℂ)*(σ:ℂ) - 1) * conj w
      + ((s:ℂ)^2 - (σ:ℂ)^2*(s:ℂ) - 1) = 0 := by
    have h := congrArg conj hAB
    simpa [map_add, map_mul, map_sub, map_pow, map_one, map_ofNat,
      Complex.conj_ofReal] using h
  have hne : w - conj w ≠ 0 := by
    rw [sub_ne_zero]; intro h; exact him (Complex.conj_eq_iff_im.mp h.symm)
  have hA : (σ:ℂ)^3 - 2*(s:ℂ)*(σ:ℂ) - 1 = 0 := by
    have hfac : ((σ:ℂ)^3 - 2*(s:ℂ)*(σ:ℂ) - 1) * (w - conj w) = 0 := by
      linear_combination hAB - hABc
    rcases mul_eq_zero.mp hfac with h | h
    · exact h
    · exact absurd h hne
  have hB : (s:ℂ)^2 - (σ:ℂ)^2*(s:ℂ) - 1 = 0 := by linear_combination hAB - w * hA
  have hEqA : σ^3 - 2*s*σ - 1 = 0 := by exact_mod_cast hA
  have hEqB : s^2 - σ^2*s - 1 = 0 := by exact_mod_cast hB
  have hσne : σ ≠ 0 := by intro h; rw [h] at hEqA; norm_num at hEqA
  have hσ2 : 0 < σ^2 := by positivity
  have hs2 : 1 < s^2 := by nlinarith [mul_pos hσ2 hspos, hEqB]
  have hs1 : 1 < s := by nlinarith [hs2, hspos]
  have hnorm : ‖w‖ ^ 2 = s := by rw [hs]; exact (Complex.normSq_eq_norm_sq w).symm
  nlinarith [norm_nonneg w, hs1, hnorm, sq_nonneg (‖w‖ - 1)]

/-- **The golden quartic root is NOT Pisot** — the degree-4 separation.
For real `q > 1` with `q⁴ = q + 1`, some complex root of `x⁴ = x + 1`
other than `q` has modulus `> 1` (every non-real root does, by
`quartic_conj_norm_gt_one`).  The non-real root is exhibited: the cubic
cofactor `x³ + qx² + q²x + q³ − 1` of `(x − q)` has a real root `r` (IVT
on `[−1, 0]`), and its quadratic cofactor `x² + (q + r)x + (q² + qr + r²)`
has discriminant `−(2(q + r)² + q² + r²) < 0`, so
`z = −(q + r)/2 + i·√(3q² + 2qr + 3r²)/2` is a non-real root.

Together with `psi_pisot_not_morphic` and `Q_lt_psi` this is the
degree-4 separation: the golden quartic root `Q` and the sister root
`ψ` (`x⁴ = x³ + 1`) are both algebraic units with constant term of
modulus one (unit-ness is elementary and not a compared statement:
`Q⁻¹ = Q³ − 1`, `ψ⁻¹ = ψ³ − ψ²`), yet `Q` is not Pisot and `ψ` is.  So
the unit condition alone does not locate the Pisot boundary.  The
exhibited root is a conjugate of `Q` by Selmer irreducibility of
`x⁴ − x − 1` (Mathlib), which the statement does not invoke.  Since
`x⁴ − x³ − 1` is the image of `x⁴ − x − 1` under `x ↦ −1/x`, this theorem
and the Pisot half of `psi_pisot_not_morphic` are reciprocal
images of one root count (one root of `x⁴ − x − 1` inside the unit
circle, three outside), stated separately for the two families' sakes.
Context, not formalized: the middle term decides which disk the modulus
equation refers to — `|z|⁴ = |z + 1|` for the golden quartic,
`|z|³·|z − 1| = 1` for the sister quartic. -/
theorem Q_not_pisot {q : ℝ} (hq1 : 1 < q) (hq : q ^ 4 = q + 1) :
    ∃ z : ℂ, z ^ 4 = z + 1 ∧ z ≠ (q : ℂ) ∧ 1 < ‖z‖ := by
  obtain ⟨r, hgr⟩ : ∃ r : ℝ, r ^ 3 + q * r ^ 2 + q ^ 2 * r + q ^ 3 - 1 = 0 := by
    have hc : ContinuousOn (fun y : ℝ => y ^ 3 + q * y ^ 2 + q ^ 2 * y + q ^ 3 - 1)
        (Set.Icc (-1) 0) := by fun_prop
    have hq123 := family_descent (le_refl 4) hq1 hq
    have hmem : (0 : ℝ) ∈ Set.Icc ((-1 : ℝ) ^ 3 + q * (-1) ^ 2 + q ^ 2 * (-1) + q ^ 3 - 1)
        ((0 : ℝ) ^ 3 + q * 0 ^ 2 + q ^ 2 * 0 + q ^ 3 - 1) := by
      rw [Set.mem_Icc]
      constructor
      · nlinarith
      · nlinarith
    obtain ⟨r, -, hr⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hc hmem
    exact ⟨r, hr⟩
  have hDpos : 0 < 3 * q ^ 2 + 2 * q * r + 3 * r ^ 2 := by
    nlinarith [sq_nonneg (q + r), sq_nonneg r]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -(q + r) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = Real.sqrt (3 * q ^ 2 + 2 * q * r + 3 * r ^ 2) / 2 := ⟨_, rfl⟩
  have hbpos : 0 < b := by rw [hb]; exact div_pos (Real.sqrt_pos.mpr hDpos) two_pos
  have hb2 : b ^ 2 = (3 * q ^ 2 + 2 * q * r + 3 * r ^ 2) / 4 := by
    rw [hb, div_pow, Real.sq_sqrt hDpos.le]; ring
  have haC : (a : ℂ) = -((q : ℂ) + r) / 2 := by rw [ha]; push_cast; ring
  have hb2C : (b : ℂ) ^ 2 = (3 * (q : ℂ) ^ 2 + 2 * q * r + 3 * r ^ 2) / 4 := by
    exact_mod_cast hb2
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hgrC : (r : ℂ) ^ 3 + q * (r : ℂ) ^ 2 + (q : ℂ) ^ 2 * r + (q : ℂ) ^ 3 - 1 = 0 := by
    exact_mod_cast hgr
  have hqC : (q : ℂ) ^ 4 = (q : ℂ) + 1 := by exact_mod_cast hq
  have hh : ((a : ℂ) + b * Complex.I) ^ 2 + ((q : ℂ) + r) * ((a : ℂ) + b * Complex.I)
      + ((q : ℂ) ^ 2 + q * r + (r : ℂ) ^ 2) = 0 := by
    linear_combination (b : ℂ) ^ 2 * hI - hb2C
      + ((a : ℂ) + ((q : ℂ) + r) / 2 + 2 * b * Complex.I) * haC
  have him : ((a : ℂ) + b * Complex.I).im ≠ 0 := by
    have h : ((a : ℂ) + b * Complex.I).im = b := by simp
    rw [h]; exact hbpos.ne'
  have hz4 : ((a : ℂ) + b * Complex.I) ^ 4 = ((a : ℂ) + b * Complex.I) + 1 := by
    linear_combination (((a : ℂ) + b * Complex.I) - q) * (((a : ℂ) + b * Complex.I) - r) * hh
      + (((a : ℂ) + b * Complex.I) - q) * hgrC + hqC
  refine ⟨(a : ℂ) + b * Complex.I, hz4, ?_, quartic_conj_norm_gt_one _ hz4 him⟩
  intro h
  apply him
  rw [h]
  simp

end FamilyBoundaries
end PDT

/-! ### Axiom audit — expected: propext, Classical.choice, Quot.sound only -/

#print axioms PDT.FamilyBoundaries.family_root_exists_unique
#print axioms PDT.FamilyBoundaries.family_root_strict_anti
#print axioms PDT.FamilyBoundaries.family_morphic_boundary
#print axioms PDT.FamilyBoundaries.no_unit_circle_root
#print axioms PDT.FamilyBoundaries.family_le_mahlerMeasure
#print axioms PDT.FamilyBoundaries.family_measure_eq_iff_pisot
#print axioms PDT.FamilyBoundaries.siegel_conditional_closure
#print axioms PDT.FamilyBoundaries.Q_lt_psi
#print axioms PDT.FamilyBoundaries.no_primitive_cube_root
#print axioms PDT.FamilyBoundaries.b3_lt_three_halves
#print axioms PDT.FamilyBoundaries.b3_pisot_not_morphic
#print axioms PDT.FamilyBoundaries.psi_real_root_sq_lt_one
#print axioms PDT.FamilyBoundaries.psi_pisot_not_morphic
#print axioms PDT.FamilyBoundaries.quartic_conj_norm_gt_one
#print axioms PDT.FamilyBoundaries.Q_not_pisot
