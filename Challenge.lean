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

/-!
# The comparator challenge: what this repository claims, stated against Mathlib alone

This file is the **trusted statement of record** for `leanprover/comparator` (see
`comparator/*.json` and `lake test`).  It imports *nothing but Mathlib*, re-declares — verbatim —
the definitions that occur in the certified theorems, and then states those theorems with `sorry`
proofs.  `Solution.lean` merely imports the real development.  Comparator then checks that

1. every constant in the transitive closure of these statements is **identical** in the challenge
   and the solution environments (so `SZ.MahlerZ` here really is the set the repository proves
   things about — a `𝒵` that had quietly dropped the `ξ ≠ 0` clause, and so admitted every `α`
   through `ξ = 0`, or a `Pair` that had lost `|β| < 1` and so stopped describing a Pisot
   number, would be caught here),
2. the solution's proofs use **no axioms beyond those permitted** by the config, and
3. the solution's environment is **re-accepted by the Lean kernel** from a fresh export, with no
   `.olean` loaded.

Consequently, auditing this repository's certified claims reduces to reading *this file*.

## The three configs

The paper — *Even integral parts of powers of quadratic Pisot numbers*
(doi:10.13140/RG.2.2.20582.79689) — has four lettered theorems, and they are not independent.
Theorem A is a corollary of Theorem B; the closing clauses of Theorems C and D are corollaries of
their opening ones.  The configs therefore name the **smallest subset of A–D that pulls in all of
A–D**: one theorem each for B, C and D, one config each.

| Config | Paper | Theorem name |
| --- | --- | --- |
| `classification.json` | Theorem B | `SZ.quadPisot_mem_S_iff` |
| `silver.json` | Theorem C | `SZ.floor_silver_pell` |
| `design.json` | Theorem D | `SZ.dvd_floor_of_neg` |

Every configuration permits **the same three axioms** — `propext`, `Quot.sound`,
`Classical.choice`, the classical core of Lean, "std3".  That uniformity *is* the claim: no
statement below rests on a `sorry`, on cited literature, or on native compilation.  In
particular the four `𝒵` cells and the one `𝒮` cell of the classification are all *proved* here,
so nothing from [Dub06EO] — not Tijdeman's construction, not the strong-Pisot decay, not the
Dubickas–Zaimi confinement — appears as an axiom.

## What the omitted theorems cost the reader: three short derivations

Nothing is hidden by the reduction to `{B, C, D}`; each omitted statement is a few lines from a
certified one, and those lines are here.

**Theorem A — no quadratic Pisot number greater than `2` lies in `𝒮` — from Theorem B.**
Since `√5 < 3`, the golden mean `φ = (1+√5)/2` is less than `2`.  So a quadratic Pisot number
`α > 2` satisfies `α ≠ φ`, and `quadPisot_mem_S_iff` gives `α ∉ 𝒮`.  (The repository does record
this corollary, as `SZ.quadPisot_notMem_S_of_two_lt`; adding that name to
`comparator/classification.json` certifies it directly, at no extra cost.)

**Theorem C's remaining clauses — every `⌊ξ(1+√2)ⁿ⌋` is even, hence `1 + √2 ∈ 𝒵` — from the
Pell identity.**  From `P₀ = 0`, `P₁ = 1` and `P_{n+2} = 2P_{n+1} + P_n` one gets
`P_{n+2} ≡ P_n (mod 2)`, hence `P_n ≡ n (mod 2)` for every `n`; so `P_n - [n odd]` is even.  By
`floor_silver_pell` these are exactly the integral parts `⌊ξ(1+√2)^{n+1}⌋`, and
`ξ = (2-√2)/4 ≠ 0`, which is the definition of `1 + √2 ∈ 𝒵` (the quantifier there is `n ≥ 1`).

**Theorem D's closing clause — all but finitely many `⌊ξαⁿ⌋` are composite — from the
divisibility.**  `β < 0 < α - β` makes `ξ = -β/(α-β)` positive, and `α > 1`, so `ξαⁿ → ∞` and
`⌊ξαⁿ⌋ > m` from some point on.  An integer larger than `m ≥ 2` and divisible by `m` is
composite.

## What the challenge deliberately does *not* restate

Seven objects appear below: `SZ.MahlerZ` and `SZ.S`, the two sets under study; `SZ.IsQuadPisot`
and `SZ.golden`, which Theorem B quantifies over; `SZ.pell`, the sequence Theorem C computes;
and `SZ.Pair` together with `SZ.xiDesign`, the hypothesis and the closed-form multiplier of
Theorem D.  Nothing else — not the integer recurrence `SZ.rec2` that drives the proofs, not the
exact floor identity `SZ.floorNeg` it feeds, not the even greedy of `SZ/Tijdeman.lean`, not the
`(mod 6)` bookkeeping of `SZ/QuadThm6.lean`, not the Fibonacci-parity obstruction of
`SZ/GoldenS.lean`.  The whole trace apparatus is *quantified away* before comparator sees a
statement, and its correctness is nowhere assumed: the development consists of ordinary Lean
theorems, and step 3 re-checks them in the kernel along with everything else in the transitive
closure of the certified statements.

One module suffices here.  The only definition that is not a plain one-liner is `SZ.pell`, whose
equation compiler output (`SZ.pell.match_1`, `SZ.pell._f`) is generated afresh in this module
rather than shared with a neighbour, exactly as it is in `SZ/Silver.lean`; there is no matcher
sharing whose module structure the challenge would have to mirror.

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

/-- **Dubickas's set `𝒵`** ([Dub06EO] p. 331): the real numbers `α > 1` for which some
nonzero real `ξ` makes every integral part `⌊ξ αⁿ⌋`, `n ≥ 1`, even. -/
def MahlerZ : Set ℝ :=
  {α : ℝ | 1 < α ∧ ∃ ξ : ℝ, ξ ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n → Even ⌊ξ * α ^ n⌋}

/-- **Dubickas's set `𝒮`** ([Dub06EO] p. 331): the complement of `𝒵` in `(1, ∞)`.  For
`α ∈ 𝒮`, *every* nonzero `ξ` produces infinitely many odd `⌊ξ αⁿ⌋`. -/
def S : Set ℝ := {α : ℝ | 1 < α} \ MahlerZ

/-- **A quadratic Pisot number**: `α > 1` is an algebraic integer of degree `2` whose
conjugate `β` is a nonzero real in the open unit disc.  Presented by the symmetric
functions `α + β = a` and `α β = -b`. -/
def IsQuadPisot (α : ℝ) : Prop :=
  1 < α ∧ ∃ (β : ℝ) (a b : ℤ), β ≠ 0 ∧ |β| < 1 ∧ α + β = (a : ℝ) ∧ α * β = -(b : ℝ)

/-- The golden mean. -/
noncomputable def golden : ℝ := (1 + Real.sqrt 5) / 2

/-- The Pell numbers `0, 1, 2, 5, 12, 29, …`. -/
def pell : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => 2 * pell (n + 1) + pell n

/-- A **real quadratic pair**: `α > 1` and `|β| < 1` are the two roots of `x² = a x + b`,
presented by their symmetric functions so that no square root has to be constructed. -/
structure Pair (α β : ℝ) (a b : ℤ) : Prop where
  /-- the dominant root exceeds `1` -/
  one_lt : 1 < α
  /-- the second root is inside the unit disc -/
  absLt : |β| < 1
  /-- `α + β = a` -/
  sum : α + β = (a : ℝ)
  /-- `α β = -b` -/
  prod : α * β = -(b : ℝ)

/-- The designed multiplier `ξ = -β/(α-β) ∈ ℚ(α)`.  At `α = 1 + √2` it is `(2-√2)/4`. -/
noncomputable def xiDesign (α β : ℝ) : ℝ := -β / (α - β)

/-! ### `classification.json` — Theorem B

The first complete `𝒮`/`𝒵` verdict for a natural class of algebraic numbers.  Five cells
exhaust the quadratic Pisot numbers and four of them land in `𝒵`; the fifth is the golden
mean, which [Dub06EO] Theorem 2(ii) places in `𝒮`.  All five are proved in the repository,
so the classification carries no citation. -/

/-- **Theorem B.**  Among the quadratic Pisot numbers, membership in `𝒮` characterises the
golden mean.  Equivalently: every quadratic Pisot number other than `φ` lies in `𝒵`.

Its corollary **Theorem A** — no quadratic Pisot number greater than `2` lies in `𝒮`, so
[Dub06EO] Problem 5 loses its whole natural class — follows because `φ < 2`. -/
theorem quadPisot_mem_S_iff {α : ℝ} (h : IsQuadPisot α) : α ∈ S ↔ α = golden := sorry

/-! ### `silver.json` — Theorem C

The headline instance: `1 + √2`, the Pisot number that evades every engine of [Dub06EO]
(Tijdeman's construction needs `α ≥ 3`; the strong-Pisot trace decay needs a positive second
conjugate; the Dubickas–Zaimi confinement needs `P_α(1) ≤ -3`, and here `P_α(1) = -2` puts the
confinement target at exactly the even/odd threshold `1/2`).  The orbit is computed outright,
not merely bounded. -/

/-- **Theorem C.**  With `ξ = (2-√2)/4`, the integral parts of `ξ (1+√2)ⁿ` are the Pell
numbers, shifted and corrected by the parity of the exponent:
`⌊ξ (1+√2)^{n+1}⌋ = P_n - [n odd]`.  The first terms are `0, 0, 0, 2, 4, 12, 28, 70, 168, …`,
all even — whence `1 + √2 ∈ 𝒵`. -/
theorem floor_silver_pell (n : ℕ) :
    ⌊(2 - Real.sqrt 2) / 4 * (1 + Real.sqrt 2) ^ (n + 1)⌋
      = pell n - (if n % 2 = 0 then 0 else 1) := sorry

/-! ### `design.json` — Theorem D

The mechanism of Theorem C at a general modulus: *sign-compensated trace parity*.  Where
[Dub06EO] Theorem 6 confines `{ξ αⁿ}` to an `ε`-neighbourhood of `1/|P_α(1)|` with an
`ε`-dependent `ξ`, the design gives an **exact congruence** from a closed-form `ξ ∈ ℚ(α)`, for
every `n ≥ 0`, with no threshold and no limit. -/

/-- **Theorem D.**  Let `α > 1` and `β ∈ (-1,0)` be the two roots of `x² - a x - b`, and put
`ξ = -β/(α-β)`.  If `m ∣ a` and `m ∣ b - 1`, then `m ∣ ⌊ξ αⁿ⌋` for every `n ≥ 0`.

Its corollary: for `m ≥ 2` all but finitely many `⌊ξ αⁿ⌋` are composite, since `ξ > 0` and
`α > 1` push them past `m`. -/
theorem dvd_floor_of_neg {α β : ℝ} {a b m : ℤ} (h : Pair α β a b) (hβ : β < 0) (ha : m ∣ a)
    (hb : m ∣ (b - 1)) (n : ℕ) : m ∣ ⌊xiDesign α β * α ^ n⌋ := sorry

end SZ
