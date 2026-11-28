module
public import PdtFamilyBoundaries

@[expose] public section
/-!
# InverseTickCount — the exact root count of `X^n − X − 1`

For every `n ≥ 2` the trinomial `X^n − X − 1` has exactly
`1 + 2⌊(2n − 1)/6⌋` complex roots outside the unit circle, none on it, and
the remaining `n − 1 − 2⌊(2n − 1)/6⌋` inside (Bohl 1908; Drungilas–
Jankauskas–Junevičius 2024, Prop. 3).

The proof is Bohl's triangle parametrization made existential: no Rouché
theorem, argument principle or monotonicity lemma is used. For a modulus
`u` in `[s, r]` (with `s ∈ (0, 1)` the root of `uⁿ + u = 1` and `r > 1` the
family root), the triangle with sides `uⁿ, u, 1` has angle `θ(u)` at the
origin, where `cos θ(u) = c(u) = (u²ⁿ − 1 − u²)/(2u)`; the point
`z(u) = u·e^{iθ(u)}` then satisfies `|1 + z(u)| = uⁿ`, and `1 + z(u)` has
argument `φ(u) = arccos((1 + u·c(u))/uⁿ)`. The real function
`G(u) = n·θ(u) − φ(u)` is continuous on `[s, r]`, with `G(s) = nπ`,
`G(1) = (2n − 1)π/3`, `G(r) = 0`, and `G(u) ∈ 2πℤ` forces `z(u)ⁿ = 1 + z(u)`.
The intermediate value theorem hits every level `2πj` strictly between the
endpoint values; distinct levels give distinct moduli, hence distinct
roots. With the complex conjugates, the real root `r` and (for even `n`)
the real root `−s`, this exhibits `n` distinct roots of a degree-`n`
polynomial, so the counts are exact.
-/

namespace InverseTick

open Polynomial ComplexConjugate Real

/-! ### The triangle parametrization -/

/-- The cosine of the triangle angle at the origin. -/
noncomputable def cfun (n : ℕ) (u : ℝ) : ℝ := ((u ^ n) ^ 2 - 1 - u ^ 2) / (2 * u)

/-- The triangle angle at the origin. -/
noncomputable def theta (n : ℕ) (u : ℝ) : ℝ := Real.arccos (cfun n u)

/-- The argument of `1 + z(u)`. -/
noncomputable def phi (n : ℕ) (u : ℝ) : ℝ := Real.arccos ((1 + u * cfun n u) / u ^ n)

/-- Bohl's angle function. -/
noncomputable def G (n : ℕ) (u : ℝ) : ℝ := n * theta n u - phi n u

/-- The candidate root of modulus `u`, in the closed upper half-plane. -/
noncomputable def zr (n : ℕ) (u : ℝ) : ℂ := (u : ℂ) * Complex.exp ((theta n u : ℂ) * Complex.I)

lemma cfun_mul {n : ℕ} {u : ℝ} (hu : 0 < u) :
    (u ^ n) ^ 2 = 1 + 2 * u * cfun n u + u ^ 2 := by
  unfold cfun
  field_simp
  ring

lemma neg_one_le_cfun {n : ℕ} {u : ℝ} (hu : 0 < u) (h : |1 - u| ≤ u ^ n) :
    -1 ≤ cfun n u := by
  unfold cfun
  rw [le_div_iff₀ (by positivity)]
  have h2 : (1 - u) ^ 2 ≤ (u ^ n) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith

lemma neg_one_lt_cfun {n : ℕ} {u : ℝ} (hu : 0 < u) (h : |1 - u| < u ^ n) :
    -1 < cfun n u := by
  unfold cfun
  rw [lt_div_iff₀ (by positivity)]
  have h2 : (1 - u) ^ 2 < (u ^ n) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
  nlinarith

lemma cfun_le_one {n : ℕ} {u : ℝ} (hu : 0 < u) (h : u ^ n ≤ 1 + u) :
    cfun n u ≤ 1 := by
  unfold cfun
  rw [div_le_iff₀ (by positivity)]
  have h2 : (u ^ n) ^ 2 ≤ (1 + u) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  nlinarith

lemma cfun_lt_one {n : ℕ} {u : ℝ} (hu : 0 < u) (h : u ^ n < 1 + u) :
    cfun n u < 1 := by
  unfold cfun
  rw [div_lt_iff₀ (by positivity)]
  have h2 : (u ^ n) ^ 2 < (1 + u) ^ 2 := pow_lt_pow_left₀ h (by positivity) two_ne_zero
  nlinarith

lemma norm_zr {n : ℕ} {u : ℝ} (hu : 0 < u) : ‖zr n u‖ = u := by
  unfold zr
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hu]

lemma zr_re (n : ℕ) (u : ℝ) : (zr n u).re = u * Real.cos (theta n u) := by
  unfold zr
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma zr_im (n : ℕ) (u : ℝ) : (zr n u).im = u * Real.sin (theta n u) := by
  unfold zr
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

lemma zr_im_pos {n : ℕ} {u : ℝ} (hu : 0 < u) (h1 : -1 < cfun n u) (h2 : cfun n u < 1) :
    0 < (zr n u).im := by
  rw [zr_im, theta, Real.sin_arccos]
  apply mul_pos hu
  apply Real.sqrt_pos.2
  nlinarith

/-- **The root criterion**: if `G(u) ∈ 2πℤ` then `z(u)ⁿ = z(u) + 1`. -/
lemma zr_root {n : ℕ} {u : ℝ} (hu : 0 < u) (h1 : -1 ≤ cfun n u) (h2 : cfun n u ≤ 1)
    {j : ℤ} (hG : G n u = 2 * π * j) : zr n u ^ n = zr n u + 1 := by
  set c := cfun n u with hc
  have hkey := cfun_mul (n := n) hu
  rw [← hc] at hkey
  have hun : 0 < u ^ n := pow_pos hu n
  set a := (1 + u * c) / u ^ n with ha
  have hau : a * u ^ n = 1 + u * c := by rw [ha]; field_simp
  have ha2 : a ^ 2 ≤ 1 := by
    have : (a * u ^ n) ^ 2 ≤ (u ^ n) ^ 2 := by
      have hcc : 0 ≤ u ^ 2 * (1 - c ^ 2) := mul_nonneg (sq_nonneg u) (by nlinarith)
      rw [hau, hkey]; nlinarith
    have hpos : 0 < (u ^ n) ^ 2 := by positivity
    nlinarith
  have ha1 : -1 ≤ a := by nlinarith
  have ha1' : a ≤ 1 := by nlinarith
  -- `1 + z(u) = uⁿ e^{iφ}`
  have hone : zr n u + 1 = ((u ^ n : ℝ) : ℂ) * Complex.exp ((phi n u : ℂ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.add_re, zr_re, Complex.one_re, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, phi, ← hc, ← ha, Real.cos_arccos ha1 ha1', theta, ← hc,
        Real.cos_arccos h1 h2]
      linarith
    · rw [Complex.add_im, zr_im, Complex.one_im, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im, phi, ← hc, ← ha, Real.sin_arccos, theta, ← hc,
        Real.sin_arccos, add_zero]
      have hs1 : 0 ≤ Real.sqrt (1 - c ^ 2) := Real.sqrt_nonneg _
      have hs2 : 0 ≤ Real.sqrt (1 - a ^ 2) := Real.sqrt_nonneg _
      have hq1 : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
      have hq2 : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
      have hsq : (u * Real.sqrt (1 - c ^ 2)) ^ 2 = (u ^ n * Real.sqrt (1 - a ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, hq1, hq2]
        have : (u ^ n) ^ 2 * (1 - a ^ 2) = (u ^ n) ^ 2 - (a * u ^ n) ^ 2 := by ring
        rw [this, hau, hkey]; ring
      exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  have hnth : (n : ℝ) * theta n u = phi n u + 2 * π * j := by
    unfold G at hG; linarith
  rw [hone]
  unfold zr
  rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]
  congr 1
  have : (n : ℂ) * ((theta n u : ℂ) * Complex.I) =
      (phi n u : ℂ) * Complex.I + (j : ℂ) * (2 * π * Complex.I) := by
    have hc' : ((n : ℝ) * theta n u : ℝ) = (phi n u + 2 * π * j : ℝ) := hnth
    have := congrArg (fun x : ℝ => (x : ℂ) * Complex.I) hc'
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_intCast, Complex.ofReal_ofNat] at this
    linear_combination this
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]


/-! ### Endpoint values of `G` -/

lemma arccos_half : Real.arccos (1 / 2) = π / 3 := by
  rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

lemma G_at_r {n : ℕ} {r : ℝ} (hr : 0 < r) (hrn : r ^ n = r + 1) : G n r = 0 := by
  have hc : cfun n r = 1 := by
    unfold cfun; rw [hrn]; field_simp; ring
  have ha : (1 + r * cfun n r) / r ^ n = 1 := by
    rw [hc, hrn, mul_one, add_comm, div_self (by positivity)]
  unfold G theta phi
  rw [ha, hc, Real.arccos_one]; ring

lemma G_at_s {n : ℕ} {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (hsn : s ^ n + s = 1) :
    G n s = n * π := by
  have hsn' : s ^ n = 1 - s := by linarith
  have hc : cfun n s = -1 := by
    unfold cfun; rw [hsn']; field_simp; ring
  have ha : (1 + s * cfun n s) / s ^ n = 1 := by
    rw [hc, hsn', mul_neg_one, ← sub_eq_add_neg, div_self (by linarith)]
  unfold G theta phi
  rw [ha, hc, Real.arccos_one, Real.arccos_neg_one]; ring

lemma G_at_one (n : ℕ) : G n 1 = (2 * n - 1) * π / 3 := by
  have hc : cfun n 1 = -(1 / 2) := by
    unfold cfun; norm_num
  have ha : (1 + 1 * cfun n 1) / (1 : ℝ) ^ n = 1 / 2 := by
    rw [hc, one_pow]; norm_num
  unfold G theta phi
  rw [ha, hc, Real.arccos_neg, arccos_half]; ring

/-! ### The modulus interval `[s, r]` -/

lemma exists_s {n : ℕ} (hn : 2 ≤ n) : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s ^ n + s = 1 := by
  have hc : ContinuousOn (fun y : ℝ => y ^ n + y) (Set.Icc 0 1) := by fun_prop
  have hmem : (1 : ℝ) ∈ Set.Icc ((0 : ℝ) ^ n + 0) ((1 : ℝ) ^ n + 1) := by
    rw [zero_pow (by omega), one_pow]; constructor <;> norm_num
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc hmem
  simp only at hs
  refine ⟨s, ?_, ?_, hs⟩
  · rcases lt_or_eq_of_le hs0 with h | h
    · exact h
    · rw [← h, zero_pow (by omega)] at hs; norm_num at hs
  · rcases lt_or_eq_of_le hs1 with h | h
    · exact h
    · rw [h, one_pow] at hs; norm_num at hs

lemma cfun_mem {n : ℕ} (hn : 2 ≤ n) {s r u : ℝ} (hs0 : 0 < s) (hs : s ^ n + s = 1)
    (hr : r ^ n = r + 1) (hsu : s ≤ u) (hur : u ≤ r) :
    -1 ≤ cfun n u ∧ cfun n u ≤ 1 := by
  have hu : 0 < u := lt_of_lt_of_le hs0 hsu
  rcases le_total u 1 with h1 | h1
  · have hp : s ^ n ≤ u ^ n := pow_le_pow_left₀ hs0.le hsu n
    have hpu : u ^ n ≤ 1 := pow_le_one₀ hu.le h1
    refine ⟨neg_one_le_cfun hu ?_, cfun_le_one hu (by linarith)⟩
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hp : u ≤ u ^ n := le_self_pow₀ h1 (by omega)
    refine ⟨neg_one_le_cfun hu ?_, cfun_le_one hu ?_⟩
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rcases lt_or_eq_of_le hur with h | h
      · have := PDT.FamilyBoundaries.pow_sub_self_strictMono hn h1 h
        linarith
      · rw [h, hr]; linarith

lemma cfun_mem_strict {n : ℕ} (hn : 2 ≤ n) {s r u : ℝ} (hs0 : 0 < s) (hs : s ^ n + s = 1)
    (hr : r ^ n = r + 1) (hsu : s < u) (hur : u < r) :
    -1 < cfun n u ∧ cfun n u < 1 := by
  have hu : 0 < u := lt_trans hs0 hsu
  rcases le_total u 1 with h1 | h1
  · have hp : s ^ n ≤ u ^ n := pow_le_pow_left₀ hs0.le hsu.le n
    have hpu : u ^ n ≤ 1 := pow_le_one₀ hu.le h1
    refine ⟨neg_one_lt_cfun hu ?_, cfun_lt_one hu (by linarith)⟩
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hp : u ≤ u ^ n := le_self_pow₀ h1 (by omega)
    refine ⟨neg_one_lt_cfun hu ?_, cfun_lt_one hu ?_⟩
    · rw [abs_of_nonpos (by linarith)]; linarith
    · have := PDT.FamilyBoundaries.pow_sub_self_strictMono hn h1 hur
      linarith

lemma G_continuousOn (n : ℕ) {a b : ℝ} (ha : 0 < a) : ContinuousOn (G n) (Set.Icc a b) := by
  have hne : ∀ x ∈ Set.Icc a b, x ≠ 0 := fun x hx => (lt_of_lt_of_le ha hx.1).ne'
  have hc : ContinuousOn (cfun n) (Set.Icc a b) := by
    unfold cfun
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun x hx => mul_ne_zero two_ne_zero (hne x hx))
  have ha2 : ContinuousOn (fun u => (1 + u * cfun n u) / u ^ n) (Set.Icc a b) :=
    ContinuousOn.div (continuousOn_const.add (continuousOn_id.mul hc)) (by fun_prop)
      (fun x hx => pow_ne_zero n (hne x hx))
  unfold G theta phi
  exact (continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn hc)).sub
    (Real.continuous_arccos.comp_continuousOn ha2)

/-! ### The intermediate value step -/

lemma exists_level_inner {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hs : s ^ n + s = 1) (j : ℕ) (hj1 : 2 * n < 6 * j + 1) (hj2 : 2 * j < n) :
    ∃ u, s < u ∧ u < 1 ∧ G n u = 2 * π * j := by
  have hj1' : (2 * n : ℝ) < 6 * j + 1 := by exact_mod_cast hj1
  have hj2' : (2 * j : ℝ) < n := by exact_mod_cast hj2
  have hpi := Real.pi_pos
  have hmem : 2 * π * j ∈ Set.Icc (G n 1) (G n s) := by
    rw [G_at_one, G_at_s hs0 hs1 hs]
    constructor <;> nlinarith
  obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ :=
    intermediate_value_Icc' hs1.le (G_continuousOn n hs0) hmem
  refine ⟨u, ?_, ?_, hu⟩
  · rcases lt_or_eq_of_le hu0 with h | h
    · exact h
    · rw [← h, G_at_s hs0 hs1 hs] at hu; nlinarith
  · rcases lt_or_eq_of_le hu1 with h | h
    · exact h
    · rw [h, G_at_one] at hu
      have h6 : (2 * n : ℝ) - 1 = 6 * j := by nlinarith
      have h6' : 2 * n = 6 * j + 1 := by
        have : ((2 * n : ℕ) : ℝ) = ((6 * j + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega

lemma exists_level_outer {n : ℕ} {r : ℝ} (hr1 : 1 < r) (hr : r ^ n = r + 1)
    (j : ℕ) (hj0 : 1 ≤ j) (hj : 6 * j + 1 < 2 * n) :
    ∃ u, 1 < u ∧ u < r ∧ G n u = 2 * π * j := by
  have hj0' : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have hj' : (6 * j + 1 : ℝ) < 2 * n := by exact_mod_cast hj
  have hpi := Real.pi_pos
  have hmem : 2 * π * j ∈ Set.Icc (G n r) (G n 1) := by
    rw [G_at_one, G_at_r (by linarith) hr]
    constructor <;> nlinarith
  obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ :=
    intermediate_value_Icc' hr1.le (G_continuousOn n one_pos) hmem
  refine ⟨u, ?_, ?_, hu⟩
  · rcases lt_or_eq_of_le hu0 with h | h
    · exact h
    · rw [← h, G_at_one] at hu; nlinarith
  · rcases lt_or_eq_of_le hu1 with h | h
    · exact h
    · rw [h, G_at_r (by linarith) hr] at hu; nlinarith

/-- A level of `G` strictly inside `(s, r)` is a non-real root of modulus `u`
in the open upper half-plane. -/
lemma level_root {n : ℕ} (hn : 2 ≤ n) {s r u : ℝ} (hs0 : 0 < s) (hs : s ^ n + s = 1)
    (hr : r ^ n = r + 1) (hsu : s < u) (hur : u < r) {j : ℕ} (hG : G n u = 2 * π * j) :
    zr n u ^ n = zr n u + 1 ∧ 0 < (zr n u).im ∧ ‖zr n u‖ = u := by
  have hu : 0 < u := lt_trans hs0 hsu
  obtain ⟨h1, h2⟩ := cfun_mem_strict hn hs0 hs hr hsu hur
  refine ⟨zr_root hu h1.le h2.le (j := (j : ℤ)) (by rw [Int.cast_natCast]; exact hG),
    zr_im_pos hu h1 h2, norm_zr hu⟩

/-! ### Counting -/

lemma card_le_filter {S : Multiset ℂ} {p : ℂ → Prop} [DecidablePred p] (A : Finset ℂ)
    (h : ∀ z ∈ A, z ∈ S ∧ p z) : A.card ≤ (S.filter p).card := by
  have : A.val ≤ S.filter p := (Multiset.le_iff_subset A.nodup).2
    (fun z hz => Multiset.mem_filter.2 (h z hz))
  exact Multiset.card_le_card this

lemma filter_three_le (S : Multiset ℂ) :
    (S.filter (fun z => 1 < ‖z‖)).card + (S.filter (fun z => ‖z‖ < 1)).card +
      (S.filter (fun z => ‖z‖ = 1)).card ≤ Multiset.card S := by
  rw [← Multiset.card_add, ← Multiset.card_add]
  apply Multiset.card_le_card
  rw [Multiset.le_iff_count]
  intro a
  simp only [Multiset.count_add, Multiset.count_filter]
  split_ifs with h1 h2 h3 h3 h2 h3 h3 <;> first | omega | (exfalso; linarith)

lemma selmer_natDegree {n : ℕ} (hn : 2 ≤ n) : (X ^ n - X - 1 : ℂ[X]).natDegree = n := by
  have h1 : (X ^ n - X : ℂ[X]).natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp; omega
  rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [h1]; omega

lemma selmer_card_roots {n : ℕ} (hn : 2 ≤ n) :
    Multiset.card (X ^ n - X - 1 : ℂ[X]).roots = n := by
  rw [IsAlgClosed.card_roots_eq_natDegree, selmer_natDegree hn]

/-- A finite set of `n` distinct roots exhausts the degree-`n` root multiset.
This gives complete coverage and simplicity without irreducibility. -/
lemma roots_eq_val_of_card {n : ℕ} (hn : 2 ≤ n) {A : Finset ℂ}
    (hA : ∀ z ∈ A, z ^ n = z + 1) (hcard : A.card = n) :
    (X ^ n - X - 1 : ℂ[X]).roots = A.val := by
  have hle : A.val ≤ (X ^ n - X - 1 : ℂ[X]).roots := by
    apply (Multiset.le_iff_subset A.nodup).2
    intro z hz
    exact (PDT.FamilyBoundaries.selmer_mem_roots hn).2 (hA z hz)
  apply (Multiset.eq_of_le_of_card_le hle ?_).symm
  change Multiset.card (X ^ n - X - 1 : ℂ[X]).roots ≤ A.card
  rw [selmer_card_roots hn, hcard]

lemma injOn_levels {n : ℕ} {U : ℕ → ℝ} {J : Finset ℕ} (hpos : ∀ j ∈ J, 0 < U j)
    (hG : ∀ j ∈ J, G n (U j) = 2 * π * j) : Set.InjOn (fun j => zr n (U j)) J := by
  intro i hi j hj h
  have hn := congrArg norm h
  simp only at hn
  rw [norm_zr (hpos i hi), norm_zr (hpos j hj)] at hn
  have h1 := hG i hi
  rw [hn, hG j hj] at h1
  have : (i : ℝ) = j := by
    have := Real.pi_pos
    have h2 : 2 * π * ((j : ℝ) - i) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · linarith
  exact_mod_cast this

lemma card_pairs {J : Finset ℕ} {w : ℕ → ℂ} (hinj : Set.InjOn w J)
    (him : ∀ j ∈ J, 0 < (w j).im) :
    (J.image w ∪ J.image (fun j => conj (w j))).card = 2 * J.card := by
  have hinj' : Set.InjOn (fun j => conj (w j)) J := by
    intro i hi j hj h
    have := congrArg conj h
    simp only [Complex.conj_conj] at this
    exact hinj hi hj this
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn hinj,
    Finset.card_image_of_injOn hinj']
  · ring
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz1
  obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hz2
  have h1 := him i hi
  have h2 := him j hj
  have := congrArg Complex.im hji
  simp only [Complex.conj_im] at this
  linarith

lemma pairs_im_ne {J : Finset ℕ} {w : ℕ → ℂ} (him : ∀ j ∈ J, 0 < (w j).im) {z : ℂ}
    (hz : z ∈ J.image w ∪ J.image (fun j => conj (w j))) : z.im ≠ 0 := by
  rcases Finset.mem_union.1 hz with h | h
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    exact (him i hi).ne'
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    simp only [Complex.conj_im, neg_ne_zero]
    exact (him i hi).ne'

lemma pairs_mem {n : ℕ} {J : Finset ℕ} {w : ℕ → ℂ} {p : ℝ → Prop}
    (hw : ∀ j ∈ J, w j ^ n = w j + 1 ∧ p ‖w j‖) {z : ℂ}
    (hz : z ∈ J.image w ∪ J.image (fun j => conj (w j))) : z ^ n = z + 1 ∧ p ‖z‖ := by
  rcases Finset.mem_union.1 hz with h | h
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    exact hw i hi
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    refine ⟨?_, ?_⟩
    · rw [← map_pow, (hw i hi).1, map_add, map_one]
    · rw [Complex.norm_conj]; exact (hw i hi).2

/-- The root construction gives the three exact region counts and simplicity
at once: its `n` distinct roots exhaust the degree-`n` polynomial. -/
theorem root_count_complete {n : ℕ} (hn : 2 ≤ n) :
    ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => 1 < ‖z‖)).card =
        1 + 2 * ((2 * n - 1) / 6) ∧
      ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => ‖z‖ < 1)).card =
        n - 1 - 2 * ((2 * n - 1) / 6) ∧
      ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => ‖z‖ = 1)).card = 0 ∧
      (X ^ n - X - 1 : ℂ[X]).roots.Nodup := by
  obtain ⟨s, hs0, hs1, hs⟩ := exists_s hn
  obtain ⟨r, ⟨hr1, hr⟩, -⟩ := PDT.FamilyBoundaries.family_root_exists_unique hn
  set k := (2 * n - 1) / 6 with hk
  set m := (n - 1) / 2 with hm
  have hkm : k ≤ m := by omega
  have hlo : ∀ j ∈ Finset.Icc 1 k, ∃ u, 1 < u ∧ u < r ∧ G n u = 2 * π * j := by
    intro j hj
    have := Finset.mem_Icc.1 hj
    exact exists_level_outer hr1 hr j this.1 (by omega)
  choose! uo huo using hlo
  have hli : ∀ j ∈ Finset.Ioc k m, ∃ u, s < u ∧ u < 1 ∧ G n u = 2 * π * j := by
    intro j hj
    have := Finset.mem_Ioc.1 hj
    exact exists_level_inner hs0 hs1 hs j (by omega) (by omega)
  choose! ui hui using hli
  have hmem : ∀ z : ℂ, z ∈ (X ^ n - X - 1 : ℂ[X]).roots ↔ z ^ n = z + 1 :=
    fun z => PDT.FamilyBoundaries.selmer_mem_roots hn
  -- the outside roots
  have hwo : ∀ j ∈ Finset.Icc 1 k, zr n (uo j) ^ n = zr n (uo j) + 1 ∧
      0 < (zr n (uo j)).im ∧ ‖zr n (uo j)‖ = uo j := fun j hj =>
    level_root hn hs0 hs hr (by linarith [(huo j hj).1]) (huo j hj).2.1 (huo j hj).2.2
  have hwi : ∀ j ∈ Finset.Ioc k m, zr n (ui j) ^ n = zr n (ui j) + 1 ∧
      0 < (zr n (ui j)).im ∧ ‖zr n (ui j)‖ = ui j := fun j hj =>
    level_root hn hs0 hs hr (hui j hj).1 (by linarith [(hui j hj).2.1]) (hui j hj).2.2
  have hinjo : Set.InjOn (fun j => zr n (uo j)) (Finset.Icc 1 k) :=
    injOn_levels (fun j hj => by linarith [(huo j hj).1]) (fun j hj => (huo j hj).2.2)
  have hinji : Set.InjOn (fun j => zr n (ui j)) (Finset.Ioc k m) :=
    injOn_levels (fun j hj => by linarith [(hui j hj).1]) (fun j hj => (hui j hj).2.2)
  set Bo := (Finset.Icc 1 k).image (fun j => zr n (uo j)) ∪
    (Finset.Icc 1 k).image (fun j => conj (zr n (uo j))) with hBo
  set Bi := (Finset.Ioc k m).image (fun j => zr n (ui j)) ∪
    (Finset.Ioc k m).image (fun j => conj (zr n (ui j))) with hBi
  have hBo_card : Bo.card = 2 * k := by
    rw [hBo, card_pairs hinjo (fun j hj => (hwo j hj).2.1), Nat.card_Icc]; omega
  have hBi_card : Bi.card = 2 * (m - k) := by
    rw [hBi, card_pairs hinji (fun j hj => (hwi j hj).2.1), Nat.card_Ioc]
  have hBo_mem : ∀ z ∈ Bo, z ^ n = z + 1 ∧ 1 < ‖z‖ := fun z hz =>
    pairs_mem (p := fun x => 1 < x)
      (fun j hj => ⟨(hwo j hj).1, by rw [(hwo j hj).2.2]; exact (huo j hj).1⟩) hz
  have hBi_mem : ∀ z ∈ Bi, z ^ n = z + 1 ∧ ‖z‖ < 1 := fun z hz =>
    pairs_mem (p := fun x => x < 1)
      (fun j hj => ⟨(hwi j hj).1, by rw [(hwi j hj).2.2]; exact (hui j hj).2.1⟩) hz
  -- lower bound outside: `Bo ∪ {r}`
  have hout : 1 + 2 * k ≤
      ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => 1 < ‖z‖)).card := by
    have hr_notin : (r : ℂ) ∉ Bo := fun h =>
      pairs_im_ne (fun j hj => (hwo j hj).2.1) h (Complex.ofReal_im r)
    have hc := Finset.card_insert_of_notMem hr_notin
    rw [hBo_card] at hc
    rw [show 1 + 2 * k = (insert (r : ℂ) Bo).card by omega]
    apply card_le_filter
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · refine ⟨(hmem _).2 (by exact_mod_cast hr), ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hr1
    · exact ⟨(hmem _).2 (hBo_mem z hz).1, (hBo_mem z hz).2⟩
  -- lower bound inside: `Bi`, plus `−s` for even `n`
  have hin : 2 * (m - k) + (if n % 2 = 0 then 1 else 0) ≤
      ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => ‖z‖ < 1)).card := by
    split_ifs with hev
    · have hs_notin : (-(s : ℂ)) ∉ Bi := fun h =>
        pairs_im_ne (fun j hj => (hwi j hj).2.1) h (by simp)
      have hc := Finset.card_insert_of_notMem hs_notin
      rw [hBi_card] at hc
      rw [← hc]
      apply card_le_filter
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · refine ⟨(hmem _).2 ?_, ?_⟩
        · have he : Even n := Nat.even_iff.2 hev
          rw [he.neg_pow]
          have : (s : ℂ) ^ n = 1 - s := by
            have : s ^ n = 1 - s := by linarith
            exact_mod_cast this
          rw [this]; ring
        · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]; exact hs1
      · exact ⟨(hmem _).2 (hBi_mem z hz).1, (hBi_mem z hz).2⟩
    · rw [add_zero, ← hBi_card]
      apply card_le_filter
      intro z hz
      exact ⟨(hmem _).2 (hBi_mem z hz).1, (hBi_mem z hz).2⟩
  have htot := filter_three_le (X ^ n - X - 1 : ℂ[X]).roots
  rw [selmer_card_roots hn] at htot
  have hcounts :
      ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => 1 < ‖z‖)).card =
          1 + 2 * k ∧
        ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => ‖z‖ < 1)).card =
          n - 1 - 2 * k ∧
        ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => ‖z‖ = 1)).card = 0 := by
    split_ifs at hin with hev <;> refine ⟨by omega, by omega, by omega⟩
  -- Retain the constructed root sets: their union also proves simplicity.
  let Ao : Finset ℂ := insert (r : ℂ) Bo
  let Ai : Finset ℂ := if n % 2 = 0 then insert (-(s : ℂ)) Bi else Bi
  have hAo : ∀ z ∈ Ao, z ^ n = z + 1 ∧ 1 < ‖z‖ := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · refine ⟨by exact_mod_cast hr, ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact hr1
    · exact hBo_mem z hz
  have hAi : ∀ z ∈ Ai, z ^ n = z + 1 ∧ ‖z‖ < 1 := by
    intro z hz
    dsimp [Ai] at hz
    split_ifs at hz with hev
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · refine ⟨?_, ?_⟩
        · have he : Even n := Nat.even_iff.2 hev
          rw [he.neg_pow]
          have hsn : (s : ℂ) ^ n = 1 - s := by
            have : s ^ n = 1 - s := by linarith
            exact_mod_cast this
          rw [hsn]
          ring
        · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
          exact hs1
      · exact hBi_mem z hz
    · exact hBi_mem z hz
  have hAo_card : Ao.card = 1 + 2 * k := by
    have hr_notin : (r : ℂ) ∉ Bo := fun h =>
      pairs_im_ne (fun j hj => (hwo j hj).2.1) h (Complex.ofReal_im r)
    dsimp [Ao]
    rw [Finset.card_insert_of_notMem hr_notin, hBo_card]
    omega
  have hAi_card : Ai.card = 2 * (m - k) + (if n % 2 = 0 then 1 else 0) := by
    dsimp [Ai]
    split_ifs with hev
    · have hs_notin : (-(s : ℂ)) ∉ Bi := fun h =>
        pairs_im_ne (fun j hj => (hwi j hj).2.1) h (by simp)
      rw [Finset.card_insert_of_notMem hs_notin, hBi_card]
    · rw [hBi_card]
      omega
  have hdis : Disjoint Ao Ai := by
    rw [Finset.disjoint_left]
    intro z hzo hzi
    linarith [(hAo z hzo).2, (hAi z hzi).2]
  have hcard : (Ao ∪ Ai).card = n := by
    rw [Finset.card_union_of_disjoint hdis, hAo_card, hAi_card]
    split_ifs <;> omega
  have hroots : (X ^ n - X - 1 : ℂ[X]).roots = (Ao ∪ Ai).val :=
    roots_eq_val_of_card hn (by
      intro z hz
      rcases Finset.mem_union.1 hz with hzo | hzi
      · exact (hAo z hzo).1
      · exact (hAi z hzi).1) hcard
  refine ⟨hcounts.1, hcounts.2.1, hcounts.2.2, ?_⟩
  rw [hroots]
  exact (Ao ∪ Ai).nodup

/-- **The three filtered counts** of the roots of `X^n − X − 1`, for every `n ≥ 2`:
`1 + 2⌊(2n−1)/6⌋` outside the unit circle, `n − 1 − 2⌊(2n−1)/6⌋` inside, none on it. -/
theorem root_count_filters {n : ℕ} (hn : 2 ≤ n) :
    ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => 1 < ‖z‖)).card =
        1 + 2 * ((2 * n - 1) / 6) ∧
      ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => ‖z‖ < 1)).card =
        n - 1 - 2 * ((2 * n - 1) / 6) ∧
      ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => ‖z‖ = 1)).card = 0 :=
  ⟨(root_count_complete hn).1, (root_count_complete hn).2.1,
    (root_count_complete hn).2.2.1⟩

/-- **The exact root count** of `X^n − X − 1` for every `n ≥ 2`: `1 + 2⌊(2n−1)/6⌋`
roots outside the unit circle, `n − 1 − 2⌊(2n−1)/6⌋` inside, none on it, and the
roots are simple by the same degree-exhaustion argument. -/
theorem root_count {n : ℕ} (hn : 2 ≤ n) :
    ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => 1 < ‖z‖)).card =
        1 + 2 * ((2 * n - 1) / 6) ∧
      ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => ‖z‖ < 1)).card =
        n - 1 - 2 * ((2 * n - 1) / 6) ∧
      ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => ‖z‖ = 1)).card = 0 ∧
      (X ^ n - X - 1 : ℂ[X]).roots.Nodup :=
  root_count_complete hn

/-- **The 2/3 limit** (Stankov, arXiv:1401.1688, Thm 1, at `a = 1`): the proportion
of the roots of `X^n − X − 1` that lie outside the unit circle tends to `2/3`. -/
theorem outside_proportion_tendsto :
    Filter.Tendsto
      (fun n : ℕ => (((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => 1 < ‖z‖)).card : ℝ) / n)
      Filter.atTop (nhds (2 / 3)) := by
  have hlo : Filter.Tendsto (fun n : ℕ => (2 / 3 : ℝ) - (4 / 3) / n) Filter.atTop
      (nhds (2 / 3)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (4 / 3 : ℝ)).const_sub (2 / 3 : ℝ)
  have hhi : Filter.Tendsto (fun n : ℕ => (2 / 3 : ℝ) + (2 / 3) / n) Filter.atTop
      (nhds (2 / 3)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 / 3 : ℝ)).const_add (2 / 3 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [(root_count_filters hn).1]
    set k := (2 * n - 1) / 6 with hk
    have h1 : 2 * n ≤ 6 * k + 7 := by omega
    have h1' : (2 * n : ℝ) ≤ 6 * (k : ℝ) + 7 := by exact_mod_cast h1
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    push_cast
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [(root_count_filters hn).1]
    set k := (2 * n - 1) / 6 with hk
    have h2 : 6 * k + 1 ≤ 2 * n := by omega
    have h2' : 6 * (k : ℝ) + 1 ≤ 2 * n := by exact_mod_cast h2
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    push_cast
    linarith

/-! ### Pisot classifications, forward and inverse-tick -/

lemma unique_iff_card_one {S : Multiset ℂ} (hS : S.Nodup) {p q : ℂ → Prop} [DecidablePred p]
    (hpq : ∀ z ∈ S, p z ∨ q z) (hdis : ∀ z ∈ S, p z → ¬ q z) :
    (∃ z ∈ S, p z ∧ ∀ w ∈ S, w ≠ z → q w) ↔ (S.filter p).card = 1 := by
  constructor
  · rintro ⟨z, hzS, hz, hw⟩
    have hle : S.filter p ≤ {z} := by
      rw [Multiset.le_iff_subset (hS.filter p)]
      intro w hw'
      obtain ⟨hwS, hpw⟩ := Multiset.mem_filter.1 hw'
      rw [Multiset.mem_singleton]
      by_contra hne
      exact hdis w hwS hpw (hw w hwS hne)
    have h1 := Multiset.card_le_card hle
    have h2 : 0 < (S.filter p).card :=
      Multiset.card_pos_iff_exists_mem.2 ⟨z, Multiset.mem_filter.2 ⟨hzS, hz⟩⟩
    simp only [Multiset.card_singleton] at h1
    omega
  · intro h
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 h
    have haS : a ∈ S.filter p := by rw [ha]; exact Multiset.mem_singleton_self a
    obtain ⟨haS', hpa⟩ := Multiset.mem_filter.1 haS
    refine ⟨a, haS', hpa, fun w hwS hne => ?_⟩
    rcases hpq w hwS with hp | hq
    · have : w ∈ S.filter p := Multiset.mem_filter.2 ⟨hwS, hp⟩
      rw [ha, Multiset.mem_singleton] at this
      exact absurd this hne
    · exact hq

lemma root_off_circle {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : z ∈ (X ^ n - X - 1 : ℂ[X]).roots) : 1 < ‖z‖ ∨ ‖z‖ < 1 := by
  have h0 := (root_count_filters hn).2.2
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil] at h0
  rcases lt_trichotomy ‖z‖ 1 with h | h | h
  · exact Or.inr h
  · exact absurd h (h0 z hz)
  · exact Or.inl h

/-- **Forward classification**: `X^n − X − 1` has exactly one root outside the
unit circle and all others strictly inside iff `n ∈ {2, 3}`. -/
theorem forward_pisot_iff {n : ℕ} (hn : 2 ≤ n) :
    (∃ z : ℂ, z ^ n = z + 1 ∧ 1 < ‖z‖ ∧ ∀ w : ℂ, w ^ n = w + 1 → w ≠ z → ‖w‖ < 1) ↔
      n = 2 ∨ n = 3 := by
  have hmem : ∀ z : ℂ, z ∈ (X ^ n - X - 1 : ℂ[X]).roots ↔ z ^ n = z + 1 :=
    fun z => PDT.FamilyBoundaries.selmer_mem_roots hn
  have key := unique_iff_card_one (root_count hn).2.2.2
    (p := fun z => 1 < ‖z‖) (q := fun z => ‖z‖ < 1)
    (fun z hz => root_off_circle hn hz) (fun z _ h1 h2 => by linarith)
  rw [(root_count_filters hn).1] at key
  have e : (∃ z : ℂ, z ^ n = z + 1 ∧ 1 < ‖z‖ ∧
      ∀ w : ℂ, w ^ n = w + 1 → w ≠ z → ‖w‖ < 1) ↔
      (∃ z ∈ (X ^ n - X - 1 : ℂ[X]).roots, 1 < ‖z‖ ∧
        ∀ w ∈ (X ^ n - X - 1 : ℂ[X]).roots, w ≠ z → ‖w‖ < 1) := by
    simp only [hmem]
  rw [e, key]
  omega

/-- **Inside-uniqueness**: `X^n − X − 1` has exactly one root inside the unit
circle and all others strictly outside iff `n ∈ {2, 4}`. -/
theorem inside_unique_iff {n : ℕ} (hn : 2 ≤ n) :
    (∃ y : ℂ, y ^ n = y + 1 ∧ ‖y‖ < 1 ∧ ∀ x : ℂ, x ^ n = x + 1 → x ≠ y → 1 < ‖x‖) ↔
      n = 2 ∨ n = 4 := by
  have hmem : ∀ z : ℂ, z ∈ (X ^ n - X - 1 : ℂ[X]).roots ↔ z ^ n = z + 1 :=
    fun z => PDT.FamilyBoundaries.selmer_mem_roots hn
  have key := unique_iff_card_one (root_count hn).2.2.2
    (p := fun z => ‖z‖ < 1) (q := fun z => 1 < ‖z‖)
    (fun z hz => (root_off_circle hn hz).symm) (fun z _ h1 h2 => by linarith)
  rw [(root_count_filters hn).2.1] at key
  have e : (∃ y : ℂ, y ^ n = y + 1 ∧ ‖y‖ < 1 ∧
      ∀ x : ℂ, x ^ n = x + 1 → x ≠ y → 1 < ‖x‖) ↔
      (∃ z ∈ (X ^ n - X - 1 : ℂ[X]).roots, ‖z‖ < 1 ∧
        ∀ w ∈ (X ^ n - X - 1 : ℂ[X]).roots, w ≠ z → 1 < ‖w‖) := by
    simp only [hmem]
  rw [e, key]
  omega

/-- Roots of the reversal are the inverses of the roots. -/
lemma reverse_isRoot_iff {n : ℕ} {w : ℂ} (hw : w ≠ 0) :
    (X ^ n - X - 1 : ℂ[X]).reverse.IsRoot w ↔ w⁻¹ ^ n = w⁻¹ + 1 := by
  let _ : Invertible w⁻¹ := invertibleOfNonzero (inv_ne_zero hw)
  have h := eval₂_reverse_eq_zero_iff (RingHom.id ℂ) w⁻¹ (X ^ n - X - 1 : ℂ[X])
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at h
  rw [IsRoot.def, h]
  simp only [eval_sub, eval_pow, eval_X, eval_one]
  rw [sub_sub, sub_eq_zero]

lemma reverse_not_isRoot_zero {n : ℕ} (hn : 2 ≤ n) :
    ¬ (X ^ n - X - 1 : ℂ[X]).reverse.IsRoot 0 := by
  rw [IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_zero_reverse,
    (PDT.FamilyBoundaries.selmer_monic_C hn).leadingCoeff]
  exact one_ne_zero

/-- **Inverse-tick classification**: the reversal of `X^n − X − 1` has exactly one
root outside the unit circle and all others strictly inside iff `n ∈ {2, 4}`. That
outside root is negative for `n ∈ {2, 4}` (`−φ`, `−ψ`), so the reversal is Pisot up
to sign: what is Pisot is the negative of its outside root. -/
theorem inverse_tick_pisot_iff {n : ℕ} (hn : 2 ≤ n) :
    (∃ z : ℂ, (X ^ n - X - 1 : ℂ[X]).reverse.IsRoot z ∧ 1 < ‖z‖ ∧
      ∀ w : ℂ, (X ^ n - X - 1 : ℂ[X]).reverse.IsRoot w → w ≠ z → ‖w‖ < 1) ↔
      n = 2 ∨ n = 4 := by
  rw [← inside_unique_iff hn]
  have hne : ∀ x : ℂ, x ^ n = x + 1 → x ≠ 0 := by
    intro x hx h0
    rw [h0, zero_pow (by omega), zero_add] at hx
    exact zero_ne_one hx
  constructor
  · rintro ⟨z, hz, hz1, hw⟩
    have hz0 : z ≠ 0 := fun h => reverse_not_isRoot_zero hn (h ▸ hz)
    refine ⟨z⁻¹, (reverse_isRoot_iff hz0).1 hz, ?_, fun x hx hxne => ?_⟩
    · rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz1
    · have hx0 := hne x hx
      have hrx : (X ^ n - X - 1 : ℂ[X]).reverse.IsRoot x⁻¹ := by
        rw [reverse_isRoot_iff (inv_ne_zero hx0), inv_inv]; exact hx
      have hxz : x⁻¹ ≠ z := fun h => hxne (by rw [← h, inv_inv])
      have := hw x⁻¹ hrx hxz
      rw [norm_inv] at this
      have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      exact (one_lt_inv₀ (inv_pos.2 hpos)).2 this |>.trans_eq (inv_inv _)
  · rintro ⟨y, hy, hy1, hx⟩
    have hy0 := hne y hy
    refine ⟨y⁻¹, ?_, ?_, fun w hw hwne => ?_⟩
    · rw [reverse_isRoot_iff (inv_ne_zero hy0), inv_inv]; exact hy
    · rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hy0)).2 hy1
    · have hw0 : w ≠ 0 := fun h => reverse_not_isRoot_zero hn (h ▸ hw)
      have hwr := (reverse_isRoot_iff hw0).1 hw
      have hwy : w⁻¹ ≠ y := fun h => hwne (by rw [← h, inv_inv])
      have := hx w⁻¹ hwr hwy
      rw [norm_inv] at this
      exact (one_lt_inv₀ (norm_pos_iff.2 hw0)).1 this

/-! ### Instances -/

lemma pin {R : ℂ → Prop} (h : ∃ z, R z ∧ 1 < ‖z‖ ∧ ∀ w, R w → w ≠ z → ‖w‖ < 1)
    {a : ℂ} (ha : R a) (ha1 : 1 < ‖a‖) : ∀ w, R w → w ≠ a → ‖w‖ < 1 := by
  obtain ⟨z, hz, hz1, hw⟩ := h
  have haz : a = z := by
    by_contra hne
    have := hw a ha hne
    linarith
  subst haz
  exact hw

/-- **The degree-4 member, inverse-tick**: the reversal of `X⁴ − X − 1` has the
outside root `−ψ` (`ψ⁴ = ψ³ + 1`, `ψ > 1`), and every other root of the
reversal lies strictly inside the unit circle. The outside root is negative:
`ψ`, not `−ψ`, is the Pisot number. -/
theorem psi_inverse_tick_root {psi : ℝ} (hpsi1 : 1 < psi) (hpsi : psi ^ 4 = psi ^ 3 + 1) :
    (X ^ 4 - X - 1 : ℂ[X]).reverse.IsRoot (-(psi : ℂ)) ∧ 1 < ‖(-(psi : ℂ))‖ ∧
      ∀ w : ℂ, (X ^ 4 - X - 1 : ℂ[X]).reverse.IsRoot w → w ≠ -(psi : ℂ) → ‖w‖ < 1 := by
  have hp0 : (psi : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; linarith
  have hroot : (X ^ 4 - X - 1 : ℂ[X]).reverse.IsRoot (-(psi : ℂ)) := by
    rw [reverse_isRoot_iff (neg_ne_zero.2 hp0)]
    have hc : (psi : ℂ) ^ 4 = (psi : ℂ) ^ 3 + 1 := by exact_mod_cast hpsi
    field_simp
    linear_combination (-1 : ℂ) * hc
  have hnorm : 1 < ‖(-(psi : ℂ))‖ := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact hpsi1
  exact ⟨hroot, hnorm, pin ((inverse_tick_pisot_iff (by norm_num)).2 (Or.inr rfl)) hroot hnorm⟩

/-- **The golden member, both ways**: `φ` is a root of `X² − X − 1` outside the unit
circle and every other root lies strictly inside; `−φ` is a root of the reversal
outside the unit circle and every other root of the reversal lies strictly inside.
The reversal's outside root is negative: Pisot up to sign. -/
theorem golden_both_ways :
    (Real.goldenRatio : ℂ) ^ 2 = (Real.goldenRatio : ℂ) + 1 ∧ 1 < ‖(Real.goldenRatio : ℂ)‖ ∧
      (∀ w : ℂ, w ^ 2 = w + 1 → w ≠ (Real.goldenRatio : ℂ) → ‖w‖ < 1) ∧
      (X ^ 2 - X - 1 : ℂ[X]).reverse.IsRoot (-(Real.goldenRatio : ℂ)) ∧
      1 < ‖(-(Real.goldenRatio : ℂ))‖ ∧
      ∀ w : ℂ, (X ^ 2 - X - 1 : ℂ[X]).reverse.IsRoot w →
        w ≠ -(Real.goldenRatio : ℂ) → ‖w‖ < 1 := by
  have h1 := Real.one_lt_goldenRatio
  have hsq := Real.goldenRatio_sq
  have hp0 : (Real.goldenRatio : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; linarith
  have hc : (Real.goldenRatio : ℂ) ^ 2 = (Real.goldenRatio : ℂ) + 1 := by exact_mod_cast hsq
  have hnorm : 1 < ‖(Real.goldenRatio : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact h1
  have hnorm' : 1 < ‖(-(Real.goldenRatio : ℂ))‖ := by rw [norm_neg]; exact hnorm
  have hroot : (X ^ 2 - X - 1 : ℂ[X]).reverse.IsRoot (-(Real.goldenRatio : ℂ)) := by
    rw [reverse_isRoot_iff (neg_ne_zero.2 hp0)]
    field_simp
    linear_combination (-1 : ℂ) * hc
  refine ⟨hc, hnorm, pin (R := fun w : ℂ => w ^ 2 = w + 1) ?_ hc hnorm, hroot, hnorm',
    pin ((inverse_tick_pisot_iff (by norm_num)).2 (Or.inl rfl)) hroot hnorm'⟩
  obtain ⟨z, hz, hz1, hw⟩ := (forward_pisot_iff (le_refl 2)).2 (Or.inl rfl)
  exact ⟨z, hz, hz1, hw⟩

/-! ### A consequence for the registered measure statements -/

/-- For `n ≥ 4` the family root lies strictly below the Mahler measure of
`X^n − X − 1`, with no Siegel hypothesis: the registered lower bound
`family_le_mahlerMeasure` and equivalence `family_measure_eq_iff_pisot`
(PALOMAR-2026-09-01-000012), with `forward_pisot_iff` in place of the Siegel
hypothesis of that entry's `siegel_conditional_closure`. -/
theorem family_lt_mahlerMeasure {n : ℕ} (hn : 4 ≤ n) {q : ℝ} (hq1 : 1 < q)
    (hq : q ^ n = q + 1) :
    q < ((X ^ n - X - 1 : ℚ[X]).map (algebraMap ℚ ℂ)).mahlerMeasure := by
  have hn2 : 2 ≤ n := by omega
  rcases lt_or_eq_of_le (PDT.FamilyBoundaries.family_le_mahlerMeasure hn2 hq1 hq) with h | h
  · exact h
  · exfalso
    have hP := (PDT.FamilyBoundaries.family_measure_eq_iff_pisot hn2 hq1 hq).1 h.symm
    have hqC : (q : ℂ) ^ n = (q : ℂ) + 1 := by exact_mod_cast hq
    have hnorm : 1 < ‖(q : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hq1
    have := (forward_pisot_iff hn2).1 ⟨q, hqC, hnorm, hP⟩
    omega

end InverseTick

/-! ### Axiom audit -/

#print axioms InverseTick.root_count
#print axioms InverseTick.outside_proportion_tendsto
#print axioms InverseTick.forward_pisot_iff
#print axioms InverseTick.inside_unique_iff
#print axioms InverseTick.inverse_tick_pisot_iff
#print axioms InverseTick.psi_inverse_tick_root
#print axioms InverseTick.golden_both_ways
#print axioms InverseTick.family_lt_mahlerMeasure
