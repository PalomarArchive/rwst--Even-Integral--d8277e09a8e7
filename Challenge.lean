/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.RingTheory.Int.Basic

/-!
# The comparator challenge: what this repository claims, stated against Mathlib alone

This file is the **trusted statement of record** for `leanprover/comparator` (see
`comparator.json` and `lake test`).  It imports *nothing but Mathlib*, re-declares — verbatim —
the definitions that occur in the certified theorems, and then states those theorems with `sorry`
proofs.  `Solution.lean` merely imports the real development.  Comparator then checks that every
constant in the transitive closure of these statements is identical in the two environments, that
the proofs use no axiom outside the permitted three, and that the solution's environment is
re-accepted by the Lean kernel from a fresh export.

Auditing this repository's certified claims therefore reduces to reading *this file*.

## The claims

Every lettered theorem of the paper — *Even integral parts of powers of quadratic Pisot numbers*,
doi:10.13140/RG.2.2.20582.79689 — is stated here in full, clause by clause, together with the
instances that show the hypothesis classes are inhabited.  All ten are compared by the single
`comparator.json`, and the sections below are grouped and labelled by the theorem they carry.

| Paper | Statements |
| --- | --- |
| Theorem A | `quadPisot_notMem_S_of_two_lt`, `isQuadPisot_silver` |
| Theorem B | `quadPisot_mem_S_iff`, `quadPisot_mem_MahlerZ`, `isQuadPisot_golden` |
| Theorem C | `floor_silver_pell`, `even_floor_silver`, `silver_mem_MahlerZ` |
| Theorem D | `dvd_floor_of_neg`, `eventually_composite` |

`comparator.json` carries no `definition_names`: every definition below is given its actual
value here, none is a hole for the solution to fill, and so no compared statement can be made
vacuous by the value a definition happens to receive.

The comparison permits **three axioms** — `propext`, `Quot.sound`,
`Classical.choice`, the classical core of Lean, "std3".  That is itself the claim: no
statement below rests on a `sorry`, on cited literature, or on native compilation.  In
particular the four `𝒵` cells and the one `𝒮` cell of the classification are all *proved* in
`SZ/`, so nothing from [Dub06EO] — not Tijdeman's construction, not the strong-Pisot decay, not
the Dubickas–Zaimi confinement — appears as an axiom.

## What the challenge deliberately does *not* restate

Seven definitions appear below, and each is forced by the type of a statement above it:
`MahlerZ` and `S` are the two sets under study; `IsQuadPisot` and `golden` are what Theorems A
and B quantify over; `pell` is the sequence Theorem C computes; `Pair` and `xiDesign` are the
hypothesis and the closed-form multiplier of Theorem D.  Nothing else is here — not the integer
recurrence `SZ.rec2` that drives every proof, not the exact floor identity `SZ.floorNeg` it
feeds, not the even greedy of `SZ/Tijdeman.lean`, not the `(mod 6)` bookkeeping of
`SZ/QuadThm6.lean`, not the Fibonacci-parity obstruction of `SZ/GoldenS.lean`.  The whole trace
apparatus is *quantified away* before comparator sees a statement, and its correctness is
nowhere assumed: the development consists of ordinary Lean theorems, and the kernel replay
re-checks them along with everything else in the transitive closure of these statements.

## References

* **[Dub06EO]** A. Dubickas, *Even and odd integral parts of powers of a real number*,
  Glasgow Math. J. **48** (2006), 331–336.  The sets `𝒮` and `𝒵`; Problem 5.
* **[DubA06]** A. Dubickas, *On the limit points of the fractional parts of powers of Pisot
  numbers*, Arch. Math. (Brno) **42** (2006), 151–158.
* **[Mah68]** K. Mahler, *An unsolved problem on the powers of 3/2*, J. Austral. Math. Soc.
  **8** (1968), 313–321.
* **[Tij72]** R. Tijdeman, *Note on Mahler's 3/2-problem*, K. Norske Vidensk. Selsk. Skr. **16**
  (1972), 1–4.
-/

namespace SZ

/-! ### The objects the claims are about -/

/-- **Dubickas's set `𝒵`** ([Dub06EO] p. 331): the real numbers `α > 1` for which some real
`ξ ≠ 0` — of either sign — makes every integral part `⌊ξ αⁿ⌋`, `n ≥ 1`, even.

Equivalently, `{ζ αⁿ} < 1/2` for all `n ≥ 1` and some `ζ ≠ 0`, by `ζ = ξ/2`; that is the form
[Dub06EO] p. 331 states, and the even-integral-part form is the one Mahler asked about. -/
def MahlerZ : Set ℝ :=
  {α : ℝ | 1 < α ∧ ∃ ξ : ℝ, ξ ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n → Even ⌊ξ * α ^ n⌋}

/-- **Dubickas's set `𝒮`** ([Dub06EO] p. 331): the complement of `𝒵` in `(1, ∞)`.  So `α ∈ 𝒮`
means `α > 1` and: for *every* real `ξ ≠ 0` there is some `n ≥ 1` with `⌊ξ αⁿ⌋` odd.  (Applying
that to `ξ α^N` in place of `ξ` upgrades "some" to "infinitely many", which is how [Dub06EO]
phrases the dichotomy; the definition itself asserts only the former.) -/
def S : Set ℝ := {α : ℝ | 1 < α} \ MahlerZ

/-- **A quadratic Pisot number**, presented by symmetric functions: `α > 1` admits a real
`β ≠ 0` with `|β| < 1`, `α + β = a ∈ ℤ` and `α β = -b ∈ ℤ`.

This is the ordinary notion, and the degree is exactly `2`.  Indeed `β = a - α` gives
`α² - a α - b = 0`, so `α` is a root of a monic integer quadratic; were `α` rational it would
be a rational root of a monic integer polynomial, hence an integer, making `β = a - α` an
integer with `|β| < 1` and `β ≠ 0` — impossible.  So `α` is a quadratic irrational and `β` is
its conjugate, inside the open unit disc: a quadratic Pisot number. -/
def IsQuadPisot (α : ℝ) : Prop :=
  1 < α ∧ ∃ (β : ℝ) (a b : ℤ), β ≠ 0 ∧ |β| < 1 ∧ α + β = (a : ℝ) ∧ α * β = -(b : ℝ)

/-- The golden mean `φ = (1+√5)/2`, the root exceeding `1` of `x² = x + 1`. -/
noncomputable def golden : ℝ := (1 + Real.sqrt 5) / 2

/-- The Pell numbers `P₀ = 0`, `P₁ = 1`, `P_{n+2} = 2 P_{n+1} + P_n`: `0, 1, 2, 5, 12, 29, …` -/
def pell : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => 2 * pell (n + 1) + pell n

/-- A **real quadratic pair**: `α + β = a` and `α β = -b`, with `α > 1` and `|β| < 1`.  The two
identities say exactly that `α` and `β` are the roots of `x² - a x - b ∈ ℤ[x]`; carrying them
instead of the polynomial keeps every statement free of constructed square roots. -/
structure Pair (α β : ℝ) (a b : ℤ) : Prop where
  /-- the dominant root exceeds `1` -/
  one_lt : 1 < α
  /-- the second root is inside the unit disc -/
  absLt : |β| < 1
  /-- `α + β = a` -/
  sum : α + β = (a : ℝ)
  /-- `α β = -b` -/
  prod : α * β = -(b : ℝ)

/-- The multiplier `ξ = -β/(α-β)` of Theorem D, an element of `ℚ(α)` written in terms of the
pair.  For a pair with `β < 0` it satisfies `0 < ξ < 1`, and at `α = 1 + √2` it is `(2-√2)/4`. -/
noncomputable def xiDesign (α β : ℝ) : ℝ := -β / (α - β)

/-! ### Theorem A

[Dub06EO] Problem 5 asks whether `𝒮` has an element greater than `2`.  Nothing here settles
that problem, but it loses its whole natural class of candidates. -/

/-- **Theorem A.**  No quadratic Pisot number greater than `2` lies in `𝒮`. -/
theorem quadPisot_notMem_S_of_two_lt {α : ℝ} (h : IsQuadPisot α) (hα : 2 < α) :
    α ∉ S := sorry

/-- The class Theorem A speaks about is inhabited above `2`: `1 + √2 = 2.414…` is a quadratic
Pisot number, and it is the case [Dub06EO] leaves open — the one that evades every engine of
that paper. -/
theorem isQuadPisot_silver : IsQuadPisot (1 + Real.sqrt 2) := sorry

/-! ### Theorem B

A complete `𝒮`/`𝒵` verdict for a natural class of algebraic numbers: five cells exhaust the
quadratic Pisot numbers; four land in `𝒵` and the fifth is the golden mean.  Complete here is
a property of the classification, not a claim about the literature — see the `limitations`
entry in `formalization.yaml`, which records novelty as unknown. -/

/-- **Theorem B.**  Among the quadratic Pisot numbers, membership in `𝒮` characterises the
golden mean. -/
theorem quadPisot_mem_S_iff {α : ℝ} (h : IsQuadPisot α) : α ∈ S ↔ α = golden := sorry

/-- **Theorem B, the `𝒵` half spelled out.**  Every quadratic Pisot number other than the
golden mean lies in `𝒵`. -/
theorem quadPisot_mem_MahlerZ {α : ℝ} (h : IsQuadPisot α) (hne : α ≠ golden) :
    α ∈ MahlerZ := sorry

/-- The golden mean is itself a quadratic Pisot number, so the right-hand side of Theorem B is
realised and its `𝒮` cell is not empty: `φ ∈ 𝒮`. -/
theorem isQuadPisot_golden : IsQuadPisot golden := sorry

/-! ### Theorem C

The headline instance: `1 + √2`, the Pisot number that evades every engine of [Dub06EO]
(Tijdeman's construction needs `α ≥ 3`; the strong-Pisot trace decay needs a positive second
conjugate; the Dubickas–Zaimi confinement needs `P_α(1) ≤ -3`, and here `P_α(1) = -2` puts the
confinement target at exactly the even/odd threshold `1/2`).  The orbit is computed outright,
not merely bounded. -/

/-- **Theorem C, the orbit.**  With `ξ = (2-√2)/4`, the integral parts of `ξ (1+√2)ⁿ` are the
Pell numbers, shifted and corrected by the parity of the exponent:
`⌊ξ (1+√2)^{n+1}⌋ = P_n - [n odd]`.  The first terms are `0, 0, 0, 2, 4, 12, 28, 70, 168, …` -/
theorem floor_silver_pell (n : ℕ) :
    ⌊(2 - Real.sqrt 2) / 4 * (1 + Real.sqrt 2) ^ (n + 1)⌋
      = pell n - (if n % 2 = 0 then 0 else 1) := sorry

/-- **Theorem C, the parity.**  Every one of those integers is even — including at `n = 0`. -/
theorem even_floor_silver (n : ℕ) :
    Even ⌊(2 - Real.sqrt 2) / 4 * (1 + Real.sqrt 2) ^ n⌋ := sorry

/-- **Theorem C, the conclusion.**  `1 + √2 ∈ 𝒵`, on the explicit witness `ξ = (2-√2)/4`. -/
theorem silver_mem_MahlerZ : (1 + Real.sqrt 2) ∈ MahlerZ := sorry

/-! ### Theorem D

The mechanism of Theorem C at a general modulus.  Where [Dub06EO] Theorem 6 confines `{ξ αⁿ}`
to an `ε`-neighbourhood of `1/|P_α(1)|` with an `ε`-dependent `ξ`, the design gives an **exact
congruence** from a closed-form `ξ ∈ ℚ(α)`, for every `n ≥ 0`, with no threshold and no
limit. -/

/-- **Theorem D, the congruence.**  Let `α > 1` and `β ∈ (-1,0)` be the roots of
`x² - a x - b ∈ ℤ[x]` and put `ξ = -β/(α-β)`.  If `m ∣ a` and `m ∣ b - 1`, then `m ∣ ⌊ξ αⁿ⌋`
for every `n ≥ 0`. -/
theorem dvd_floor_of_neg {α β : ℝ} {a b m : ℤ} (h : Pair α β a b) (hβ : β < 0) (ha : m ∣ a)
    (hb : m ∣ (b - 1)) (n : ℕ) : m ∣ ⌊xiDesign α β * α ^ n⌋ := sorry

/-- **Theorem D, the arithmetic corollary.**  If moreover `m ≥ 2`, then all but finitely many
`⌊ξ αⁿ⌋` are composite — that is, exceed `1` and fail to be prime. -/
theorem eventually_composite {α β : ℝ} {a b m : ℤ} (h : Pair α β a b) (hβ : β < 0) (hm : 2 ≤ m)
    (ha : m ∣ a) (hb : m ∣ (b - 1)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ¬ Prime ⌊xiDesign α β * α ^ n⌋ ∧ 1 < ⌊xiDesign α β * α ^ n⌋ := sorry

end SZ
