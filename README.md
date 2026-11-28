# The Arithmetic of Time: forward and inverse-tick Pisot members of the family xⁿ − x − 1

Kernel-checked, in Lean 4 + Mathlib, for **every** `n ≥ 2`: the trinomial `Xⁿ − X − 1` has exactly

- `1 + 2⌊(2n − 1)/6⌋` complex roots outside the unit circle,
- none on it, and
- `n − 1 − 2⌊(2n − 1)/6⌋` inside,

and its roots are simple.

"Forward" refers to the trinomial and "inverse-tick" to its reversal `1 − Xⁿ⁻¹ − Xⁿ`, whose roots
are the inverses of the trinomial's roots. Two classifications follow from the count.

- The trinomial is **forward Pisot** (one root outside, all others strictly inside) exactly for
  `n ∈ {2, 3}`.
- The reversal has one root outside and all others strictly inside (equivalently, the trinomial
  has one root inside and all others strictly outside) exactly for `n ∈ {2, 4}`: these are the
  **inverse-tick** members. For both of them the reversal's outside root is negative, so the
  reversal is **Pisot up to sign**: what is Pisot is the negative of its outside root. At `n = 4`
  that root is `−ψ`, where `ψ⁴ = ψ³ + 1`, and at `n = 2` it is `−φ`, minus the golden ratio.

Two further statements are compared: the proportion of roots outside the circle tends to `2/3`,
and for every `n ≥ 4` the root `r_n > 1` lies strictly below the Mahler measure of `Xⁿ − X − 1`.

All of this is classical. The count is the case `p = 1` of Bohl's trinomial rule (1908). It is
printed for `zⁿ − zᵐ − 1` as Prop. 3 of Drungilas–Jankauskas–Junevičius (2024). Howell–Kyle
(2018, Thm 3) give an independent proof via the reciprocal trinomial. The classifications are
elementary corollaries of the count. **No novelty is claimed.** The contribution is a
kernel-checked proof of the all-`n` count. A search on 2026-11-28 found no earlier formalized
general-`n` root count for any trinomial family (see the literature section).

## Research interest

- **The root distribution of `xⁿ − x − 1`.** Stankov (arXiv:1401.1688, Thm 1) proved that for
  `xⁿ − ax − 1`, `0 < a ≤ 2`, the proportion of roots outside the unit circle tends to
  `(1/π) arccos(−a/2)`, which is `2/3` at `a = 1`. He used this to derive, conditionally on the
  Lind–Boyd conjecture (that the smallest Perron number of degree `n ≢ 3, 5 (mod 6)` has minimal
  polynomial `xⁿ − x − 1`), the Perron-number analogue of Boyd's Conjecture (C) (`ν_n ∼ 2n/3`;
  Boyd, Math. Comp. 45 (1985), as reported by Stankov 2014, p. 2). Statement 1 gives the exact
  count `1 + 2⌊(2n − 1)/6⌋` at every `n`; under the Lind–Boyd conjecture it is the exact number of
  conjugates outside the circle of the smallest Perron number of degree `n ≢ 3, 5 (mod 6)`.
  Statement 7 is Stankov's limit at `a = 1`, kernel-checked.
- **The forward/inverse-tick Pisot pairing.** Only three numbers arise:
  - the golden ratio `φ` (`n = 2`) is the Pisot root forward, and its negative is the reversal's
    outside root;
  - the plastic number `ρ` (`n = 3`, the smallest Pisot number, by Siegel 1944) is forward only;
  - the degree-4 member is inverse-tick only. Its reversal's outside root is `−ψ`, where
    `ψ = 1.3802775691…` is the second-smallest Pisot number (Siegel 1944).

  This pairing is not printed as such in any source we found. Its data are in Table 2 of
  Drungilas–Jankauskas–Junevičius (2024), and it is presented here as a corollary, not a theorem
  with priority.

## The compared statements (namespace `InverseTickPisot`, eight)

| # | name | statement |
|---|------|-----------|
| 1 | `root_count` | for every `n ≥ 2`, the filters of `(Xⁿ − X − 1 : ℂ[X]).roots` by `1 < ‖z‖`, `‖z‖ < 1`, `‖z‖ = 1` have cardinalities `1 + 2 * ((2n − 1)/6)`, `n − 1 − 2 * ((2n − 1)/6)`, `0`, and `roots.Nodup` |
| 2 | `forward_pisot_iff` | `(∃ z, zⁿ = z + 1 ∧ 1 < ‖z‖ ∧ ∀ w, wⁿ = w + 1 → w ≠ z → ‖w‖ < 1) ↔ n = 2 ∨ n = 3` |
| 3 | `inverse_tick_pisot_iff` | the same condition for the roots of `(Xⁿ − X − 1).reverse` `↔ n = 2 ∨ n = 4` |
| 4 | `inside_unique_iff` | `(∃ y, yⁿ = y + 1 ∧ ‖y‖ < 1 ∧ ∀ x, xⁿ = x + 1 → x ≠ y → 1 < ‖x‖) ↔ n = 2 ∨ n = 4` |
| 5 | `psi_inverse_tick_root` | for `ψ > 1`, `ψ⁴ = ψ³ + 1`: `−ψ` is a root of `(X⁴ − X − 1).reverse`, `1 < ‖−ψ‖`, and every other root of the reversal has `‖w‖ < 1` |
| 6 | `golden_both_ways` | `φ² = φ + 1` and `1 < ‖φ‖`, and every root of `X² − X − 1` other than `φ` has `‖w‖ < 1`; `−φ` is a root of `(X² − X − 1).reverse`, `1 < ‖−φ‖`, and every other root of the reversal has `‖w‖ < 1` |
| 7 | `outside_proportion_tendsto` | `card (roots.filter (1 < ‖z‖)) / n → 2/3` as `n → ∞` |
| 8 | `family_lt_mahlerMeasure` | for `n ≥ 4`, `q > 1`, `qⁿ = q + 1`: `q < M(Xⁿ − X − 1)` (`Polynomial.mahlerMeasure` over `ℂ`) |

Statements 1–4 assume `2 ≤ n`; statements 5 and 6 are fixed-degree (n = 4 and n = 2). Statement 7
is a limit over all `n`, and statement 8 assumes `4 ≤ n`. Natural-number division
`(2 * n - 1) / 6` is the floor; the natural-number subtraction in statement 1 never truncates,
since `1 + 2⌊(2n − 1)/6⌋ ≤ n` for `n ≥ 2`.

"Pisot" is spelled out in the trinomial-roots form, which does not require the outside root to be
real or positive. For (2) it agrees with the minimal-polynomial form: by Selmer irreducibility the
roots are the conjugates, and the unique outside root is the real root `r_n > 0`. For (3), (5), (6)
the reversal's unique outside root is negative (`−φ`, `−ψ`): what is Pisot is its negative.

Statement 1, verbatim from `Challenge.lean`:

```lean
theorem root_count {n : ℕ} (hn : 2 ≤ n) :
    ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => 1 < ‖z‖)).card =
        1 + 2 * ((2 * n - 1) / 6) ∧
      ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => ‖z‖ < 1)).card =
        n - 1 - 2 * ((2 * n - 1) / 6) ∧
      ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => ‖z‖ = 1)).card = 0 ∧
      (X ^ n - X - 1 : ℂ[X]).roots.Nodup
```

Every compared theorem depends on no axiom outside `propext`, `Classical.choice` and
`Quot.sound`. The package uses no `sorry` outside the Challenge placeholders, no `native_decide`,
and no `axiom`.

## The proof (module `InverseTickCount`)

The proof is Bohl's triangle, made existential. It uses no Rouché theorem, no argument principle,
no winding number, and no monotonicity of the angle function (Bohl's §4).

1. **Two real roots.**
   - Let `s ∈ (0, 1)` solve `sⁿ + s = 1`. It comes from the intermediate value theorem.
   - Let `r > 1` solve `rⁿ = r + 1`. It is `family_root_exists_unique` of the carried module.
2. **The triangle.** For `u ∈ [s, r]`, set `c(u) = (u²ⁿ − 1 − u²)/(2u)`. This lies in `[−1, 1]`:
   `u ≥ s` makes `uⁿ ≥ |1 − u|`, and `u ≤ r` makes `uⁿ ≤ 1 + u`. Define:
   - `θ(u) = arccos c(u)`;
   - `z(u) = u·e^{iθ(u)}`;
   - `φ(u) = arccos((1 + u c(u))/uⁿ)`.

   Then `|1 + z(u)| = uⁿ` and `1 + z(u) = uⁿ e^{iφ(u)}` (law of cosines; `cos_arccos`,
   `sin_arccos`).
3. **The angle function.** Let `G(u) = n θ(u) − φ(u)`. It is continuous on `[s, r]`. Its values at
   the three marked points are:
   - `G(s) = nπ`;
   - `G(1) = (2n − 1)π/3`, from `arccos(−1/2) = 2π/3` and `arccos(1/2) = π/3`;
   - `G(r) = 0`.
4. **The root criterion.** If `G(u) = 2πj`, then `z(u)ⁿ = uⁿ e^{inθ} = uⁿ e^{iφ} = 1 + z(u)`.
5. **The intermediate value step.** `(2n − 1)/6` is never an integer, so:
   - for each `j` with `1 ≤ j ≤ ⌊(2n − 1)/6⌋` there is `u ∈ (1, r)` with `G(u) = 2πj`;
   - for each `j` with `⌊(2n − 1)/6⌋ < j ≤ ⌊(n − 1)/2⌋` there is `u ∈ (s, 1)` with
     `G(u) = 2πj`.

   For `u ∈ (s, r)`, `c(u) ∈ (−1, 1)`, so `z(u)` lies in the open upper half-plane.
6. **Pigeonhole.**
   - Distinct levels give distinct moduli, hence distinct roots.
   - With their complex conjugates and `r`, this gives `1 + 2⌊(2n − 1)/6⌋` roots outside.
   - With their conjugates and, for even `n`, the real root `−s`, it gives
     `n − 1 − 2⌊(2n − 1)/6⌋` roots inside.
   - Together that is `n` roots, and `Polynomial.roots` has exactly `n` elements
     (`IsAlgClosed.card_roots_eq_natDegree`). So both lower bounds are equalities and no root lies
     on the circle.
7. **Corollaries.**
   - The simplicity conjunct of statement 1 is Selmer irreducibility (the carried
     `selmer_roots_nodup`); the three counts do not use it.
   - Statements 2 and 4 are `ℕ`-floor arithmetic (`omega`) on the two counts. They pass through
     the simplicity of the roots (Selmer).
   - Statement 3 is statement 4 transported by `z ↦ 1/z` (Mathlib's `eval₂_reverse_eq_zero_iff`).
   - Statements 5 and 6 pin the unique outside root by a direct computation.
   - Statement 7 squeezes `(1 + 2⌊(2n − 1)/6⌋)/n` between `2/3 − 4/(3n)` and `2/3 + 2/(3n)`.
   - Statement 8 combines the registered `family_le_mahlerMeasure` and
     `family_measure_eq_iff_pisot` of PALOMAR-2026-09-01-000012 with statement 2, in place of the
     Siegel hypothesis of that entry's `siegel_conditional_closure`.

## Reuse of, and overlap with, the registered family entry

The proof modules `PdtMorphic` and `PdtFamilyBoundaries` are carried from the registered entry
PALOMAR-2026-09-01-000012 (stalex444/golden-family-boundary @ fc43a625). They are identical to the
registered tree apart from the module-system header. None of that entry's compared statements is
compared here. Four overlaps are stated so that nothing is counted twice:

- The third conjunct of statement 1 is, for `n ≥ 2` and in multiset form, that entry's
  `no_unit_circle_root`. Here it is re-derived by the count: the `n` constructed roots exhaust the
  roots.
- Statements 1 and 2 at `n = 4` together contain that entry's `Q_not_pisot`.
- Statement 5 is equivalent, through the reversal and `x ↦ −x`, to the Pisot half of that entry's
  `psi_pisot_not_morphic`. Here it is re-derived as a corollary of statement 3.
- Statement 8 is the conclusion of that entry's `siegel_conditional_closure` with its Siegel
  hypothesis removed. That hypothesis is also discharged by `plastic_is_least_pisot` of
  PALOMAR-2026-11-20-000002; the proof here does not use Siegel's theorem, only statement 2.

## Relation to the literature

- **P. Bohl**, "Zur Theorie der trinomischen Gleichungen", Math. Ann. 65 (1908) 556–566,
  DOI 10.1007/BF01451170.
  - The rule (pp. 556–557) counts the roots of `axⁿ + bxᵐ + c` in `|x| < p` through the triangle
    with sides `|a|pⁿ, |b|pᵐ, |c|`.
  - At `p = 1`, `a = 1`, `b = c = −1`, `m = 1` the triangle is equilateral and the rule gives
    statement 1.
  - The proof here adapts his parametrization (§2). It replaces his monotonicity argument (§4) by
    the intermediate value theorem at each level and a pigeonhole on the degree.
- **P. Drungilas, J. Jankauskas, G. Junevičius**, "On Complex Pisot Numbers That Are Roots of
  Borwein Trinomials", Mathematics 12 (2024) 1129, DOI 10.3390/math12081129.
  - Prop. 3: `N(zⁿ − zᵐ − 1) = n − 2⌊(2n − m)/6⌋ − 1` for coprime `n > m`, where `N` counts the
    roots in `|z| < 1`.
  - Table 2 lists the Borwein trinomials with `N ≤ 2`.
- **R. Howell, D. Kyle**, "Locating trinomial zeros", Involve 11 (2018) 711–720,
  DOI 10.2140/involve.2018.11.711.
  - Thm 3 at `k = n − 1` gives the outside count for every `n`.
  - The method (modulus zones plus Rouché sectors) is not used here.
- **M. A. Brilleslyper, L. E. Schaubroeck**, Math. Mag. 91 (2018) 142–150: the interior-root
  conjecture for `zⁿ + zᵏ − 1`, with the case `k = 1` proved.
- **J. Čermák, L. Fedorková**, Amer. Math. Monthly 130 (2023) 176–181: a modern exposition of
  Bohl's rule.
- **D. Stankov**, "Boyd's conjecture", arXiv:1401.1688 (2014).
  - Thm 1: the proportion limit `(1/π) arccos(−a/2)` for `xⁿ − ax − 1`, `0 < a ≤ 2`; statement 7
    is its case `a = 1`.
  - The Perron-number analogue of Boyd's Conjecture (C) is derived conditionally on the Lind–Boyd
    conjecture. Boyd, Math. Comp. 45 (1985), is cited as reported by Stankov, p. 2.
- **C. L. Siegel**, Duke Math. J. 11 (1944) 597–602: `ρ` and `ψ` are the two smallest Pisot numbers.
  Not formalized in this package (the `ρ` half is kernel-checked as `plastic_is_least_pisot` in PALOMAR-2026-11-20-000002); no compared statement depends on it.
- **C. J. Smyth**, "On the product of the conjugates outside the unit circle of an algebraic integer", Bull. London Math. Soc. 3 (1971) 169–175: cited in the interpretation; kernel-checked in PALOMAR-2026-11-20-000002.
- **E. S. Selmer**, Math. Scand. 4 (1956) 287–302: irreducibility of `Xⁿ − X − 1`, consumed from
  Mathlib.
- **Formalizations.**
  - Mathlib (at the pin) has no Rouché theorem, argument principle or polynomial winding count.
  - hex-dev and TauCeti (Lean, outside Mathlib) have Rouché and argument-principle developments;
    they are not used here.
  - Isabelle/HOL's `Count_Complex_Roots` certifies root counts one polynomial at a time.
  - No general-`n` trinomial count was found formalized in Lean (Mathlib at the pin, hex-dev,
    TauCeti, a GitHub code search) or Isabelle/AFP. Coq/Rocq and HOL Light were not searched to
    closure.

## Related registered entries by the same author

- [PALOMAR-2026-09-01-000012](https://palomar-registry.org/entry.html?id=PALOMAR-2026-09-01-000012):
  the family boundary of `xⁿ = x + 1` (morphic iff `n ≤ 3`, circle exclusion, measure ⟺ Pisot,
  Siegel-conditional excess, degree-4 separation). Its modules are carried here.
- [PALOMAR-2026-08-31-000004](https://palomar-registry.org/entry.html?id=PALOMAR-2026-08-31-000004):
  `xᵈ − x − 1` attains the least Mahler measure above one among monic irreducible integer polynomials of
  degree `d = 2, 3, 4`, with `M⁴ = M³ + 1` at degree 4.
- [PALOMAR-2026-11-20-000002](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-20-000002):
  Smyth's theorem, `M(P) ≥ ρ` for integer polynomials with nonzero constant term whose reverse is neither `P` nor `−P`; `x³ − x − 1` attains it.
- [PALOMAR-2026-09-02-000003](https://palomar-registry.org/entry.html?id=PALOMAR-2026-09-02-000003):
  Salem's theorem (every Pisot number is a two-sided limit of Salem numbers). Version 2 adds the
  rate of approach.
- [PALOMAR-2026-11-26-000046](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000046):
  the orientation threshold 4 for the substitutions of the same family `xⁿ − x − 1`, `n ≥ 3`.
- [PALOMAR-2026-10-18-000019](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-18-000019):
  the slowest settling clock. Among substitutions on at most three letters with a Pisot eigenvalue
  the least is `ρ`, attained only by the Padovan rule and its mirror.
- [PALOMAR-2026-11-06-000005](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-06-000005):
  the settling sum `Σ_{n≥1} ‖ρⁿ‖² = ρ`.
- [PALOMAR-2026-08-19-000006](https://palomar-registry.org/entry.html?id=PALOMAR-2026-08-19-000006)
  and [PALOMAR-2026-09-04-000004](https://palomar-registry.org/entry.html?id=PALOMAR-2026-09-04-000004):
  chirality of the Padovan substitution, and chiral Padovan histories.

## Interpretation (the author's reading, not claimed by the compared statements)

The compared statements concern the complex roots of xⁿ − x − 1 and of its reversal, and nothing else.
The paragraphs below give the author's physical reading of them. The reading is hers. No part of it is an
axiom, a hypothesis or a conclusion of any statement in this package, and the theorems stand without it.

**The reading.** In Pisot Dimensional Theory the author reads multiplication by a root as one tick of a clock.
She reads the reversed polynomial xⁿ·f(1/x), whose roots are the inverses of the roots of f, as the same clock
under the inverse tick.

A clock *settles* when its integer shadow closes on it. Let λ be its root outside the unit circle. The trace
Tr(λᵏ), the sum of the k-th powers of all the roots, is an integer, and the clock settles when Tr(λᵏ) − λᵏ
tends to zero as k grows. Let λ be a real root, with |λ| > 1, of a monic irreducible integer polynomial (the trinomial, or its reversal up to sign). Then λ settles
exactly when every other root lies strictly inside the unit circle, that is, when λ or −λ is Pisot. This fact
is classical and is not part of this package: the difference is the sum of the k-th powers of the other roots.

With that fact, statements 2 and 3 (`forward_pisot_iff` and `inverse_tick_pisot_iff`) classify the
members for every n ≥ 2. In the reading's words:

- Only x² − x − 1 (the golden ratio) settles both forward and under the inverse tick (statement 6,
  `golden_both_ways`). Under the inverse tick its outside root is −φ.
- Only x³ − x − 1, whose root ρ is the plastic number, settles forward and not under the inverse tick.
- Only x⁴ − x − 1 settles under the inverse tick and not forward. What settles is not Q itself, since Q⁻¹ lies
  inside the unit circle. It is the other real root of x⁴ − x − 1, τ = −0.7245…: the reversal's outside root is
  1/τ = −ψ, where ψ⁴ = ψ³ + 1 (statement 5, `psi_inverse_tick_root`). ψ = 1.3803… is the second-smallest Pisot
  number (Siegel 1944; not formalized here).

So statements 2 and 3 give exactly one forward-only member (n = 3) and exactly one inverse-tick-only member
(n = 4). These are her theory's two polynomials. In her theory ρ carries three-dimensional structure
and Q, the real root of x⁴ − x − 1, carries four-dimensional structure. Reading this split as the origin of the
pair is hers.

**Where the mirror breaks.** The author also reads ρ as the point where the reciprocal mirror first breaks.
This rests on a separate theorem, Smyth's (1971), kernel-checked in the author's registered entry
PALOMAR-2026-11-20-000002. It says that every integer polynomial with nonzero constant term that is neither
reciprocal nor anti-reciprocal has Mahler measure at least ρ, and x³ − x − 1 attains the bound. The same entry
kernel-checks that ρ is the smallest Pisot number (Siegel 1944).

She reads the break as happening once and then acting at every tick. Forward, the shadow closes:
|ρᵏ − tₖ| ≤ 2ρ^(−k/2), where tₖ are the Perrin numbers. Under the inverse tick it does not close: the gap
t₋ₖ − ρ⁻ᵏ is unbounded. Both facts are kernel-checked in the author's private Lean development. Neither is part
of this package or compared here.

## Building

```
lake build
```

- Lean `leanprover/lean4:v4.35.0-rc2`, Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`
  (git-form require in `lakefile.toml`).
- Modules: `PdtMorphic`, `PdtFamilyBoundaries` (carried), `InverseTickCount` (the proof),
  `Challenge`, `Solution`.
- Every build prints the axiom audit. The full build record and hashes are in `BUILD.txt`.

## License

MIT (see `LICENSE`).
