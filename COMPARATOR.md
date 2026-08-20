<!--
(C) Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 (public domain).
-->

# Certifying this repository with `comparator`

[`leanprover/comparator`](https://github.com/leanprover/comparator) is a trustworthy judge
for Lean proofs. Here it is used as a **self-audit**: it checks that the development really
proves the statements this repository claims, using only the axioms this repository admits.

Given the challenge (`Challenge.lean`: the statements, importing *Mathlib only*, proofs
`sorry`) and `Solution.lean` (a bare re-export of the development), comparator independently
verifies:

1. **Statement match** — every constant in the transitive closure of the certified
   statements is *identical* in both environments. A definition that had drifted from the one
   in `Challenge.lean` — the `ξ ≠ 0` clause dropped from `MahlerZ`, so that `ξ = 0` puts every
   `α` in `𝒵`; `|β| < 1` dropped from `Pair`, so that it no longer describes a Pisot number;
   `IsQuadPisot` weakened to allow `β = 0`, so that the classification quietly acquires the
   rational integers — is caught here.
2. **Axiom discipline** — the proofs reach for no axiom outside `comparator.json`'s
   `permitted_axioms`.
3. **Kernel replay** — the exported solution environment is re-accepted from scratch by the
   Lean kernel: `lean4export` writes it out, and comparator replays it into a fresh
   environment, without loading any `.olean` at all.

Auditing the certified claims therefore reduces to **reading one file**, `Challenge.lean`.

## `comparator.json`

The submission format allows exactly one config file, so `comparator.json` is the whole
specification of what is mechanically checked: the two module names, the ten compared theorems,
and the three permitted axioms. Beyond those four required keys it carries only
`enable_nanoda: false` — nominally optional, but the pinned `comparator` v4.33.0-rc1 rejects the
file without it (`Comparator.Config.enable_nanoda: Bool expected`). There is no
`definition_names`, on which see below.

The paper — *Even integral parts of powers of quadratic Pisot numbers*,
[doi:10.13140/RG.2.2.20582.79689](https://doi.org/10.13140/RG.2.2.20582.79689) — states four
lettered theorems. Each is certified in full, clause by clause:

| Paper | Compared names | Source module |
| --- | --- | --- |
| Theorem A | `SZ.quadPisot_notMem_S_of_two_lt`, `SZ.isQuadPisot_silver` | `SZ/Classification.lean` |
| Theorem B | `SZ.quadPisot_mem_S_iff`, `SZ.quadPisot_mem_MahlerZ`, `SZ.isQuadPisot_golden` | `SZ/Classification.lean` |
| Theorem C | `SZ.floor_silver_pell`, `SZ.even_floor_silver`, `SZ.silver_mem_MahlerZ` | `SZ/Silver.lean` |
| Theorem D | `SZ.dvd_floor_of_neg`, `SZ.eventually_composite` | `SZ/PellDesign.lean`, `SZ/QuadraticDesign.lean` |

A theorem with hypotheses can be true and empty, so each conditional claim is shipped with an
instance of its hypothesis: `isQuadPisot_silver` puts `1 + √2 = 2.414…` in the class Theorem A
speaks about — above `2`, and the case [Dub06EO] leaves open — and `isQuadPisot_golden` realises
the right-hand side of Theorem B, so that its `𝒮` cell is not empty. Both are one-line
statements about a named real number, and both are compared.

### No definition holes

`comparator.json` omits `definition_names`, so it defaults to empty and every definition the
compared statements mention is given its value in `Challenge.lean` itself: `SZ.MahlerZ`,
`SZ.S`, `SZ.IsQuadPisot`, `SZ.golden`, `SZ.pell`, `SZ.Pair`, `SZ.xiDesign`. None is left for
the solution to supply.

That is deliberate. A definition hole shifts part of the mathematical content out of the file a
reader audits and into the development, and the reader then has to check that the value the
solution chose does not trivialise the theorems constrained by it — `MahlerZ` instantiated as
`Set.univ`, say, would satisfy `silver_mem_MahlerZ` while saying nothing. Here there is nothing
to check: the seven definitions are the ordinary ones, written out, each with a docstring giving
its mathematical meaning — including, for `SZ.IsQuadPisot`, the argument that its
symmetric-function presentation forces the degree to be exactly `2`, so that it is the standard
notion and not a convenient surrogate.

**All three axioms are the classical core of Lean** — `propext`, `Quot.sound`,
`Classical.choice`, "std3" — and nothing else is permitted. That *is* the claim: no statement
certified here rests on a `sorry`, on cited literature, or on native compilation. It is not a
formality — were any of these proofs to start leaning on a cited result, comparator would report
`Illegal axiom detected`, which is how a regression in the trust base gets caught rather than by
inspection of the prose.

Unlike a development whose headline theorem is discharged by a computation, this one has no
quarantine to describe:

```sh
grep -c native_decide SZ/*.lean      # zero, in every module
```

so there is no second solution module and no boundary between what is machine-checked and what
comparator can reach. The five cells of the classification — the strong-Pisot cell, Tijdeman's
`α ≥ 3` cell, the two sporadic cells `1+√2` and `1+√3`, and the golden mean on the `𝒮` side —
are all *proved* in `SZ/`, so `[Dub06EO]` appears in the docstrings and nowhere in the axiom
lists.

## What the challenge deliberately does *not* restate

`Challenge.lean` re-declares seven objects, and each is forced by the type of a certified
statement rather than introduced for convenience: `SZ.MahlerZ` and `SZ.S`, the two sets under
study; `SZ.IsQuadPisot` and `SZ.golden`, which Theorems A and B quantify over; `SZ.pell`, the
sequence Theorem C computes; and `SZ.Pair` with `SZ.xiDesign`, the hypothesis and the
closed-form multiplier of Theorem D. Nothing else. Each carries a docstring giving its ordinary
mathematical meaning — including, for `SZ.IsQuadPisot`, the argument that its symmetric-function
presentation forces the degree to be exactly `2`, so that it is the standard notion and not a
convenient surrogate.

The machinery does not appear there — not the integer recurrence `SZ.rec2` that drives every
proof, not the exact floor identity `SZ.floorNeg` it feeds, not the even greedy of
`SZ/Tijdeman.lean`, not the `(mod 6)` bookkeeping of `SZ/QuadThm6.lean`, not the
Fibonacci-parity obstruction of `SZ/GoldenS.lean`. That is not an omission but the shape of
the result: the whole trace apparatus is *quantified away* before comparator ever sees a
statement. Its correctness is nowhere assumed either — the development consists of ordinary
Lean theorems, and step 3 re-checks them in the kernel along with everything else in the
transitive closure of the certified statements.

One module suffices for the challenge. Six of the seven definitions are one-liners; the
seventh, `SZ.pell`, is compiled by pattern matching, and its auxiliaries (`SZ.pell.match_1`,
`SZ.pell._f`) are generated afresh in `Challenge.lean` exactly as they are in `SZ/Silver.lean`
— the statement match confirms it — so there is no matcher sharing whose module structure the
challenge would have to mirror.

## Install

Comparator is a Lake dependency (`lakefile.lean`), so Lake builds it and `lean4export` at this
project's toolchain — nothing to install by hand:

```sh
lake build comparator lean4export
```

`landrun` is the one exception: it has no pinned release, so build it from source. It uses
**Landlock**, so this is **Linux-only** (check with `grep LANDLOCK /boot/config-$(uname -r)`);
building it needs [Go](https://go.dev/dl/).

```sh
git clone https://github.com/Zouuup/landrun && cd landrun
go build -o ~/.local/bin/landrun cmd/landrun/main.go   # ensure ~/.local/bin is on PATH
```

## Run

```sh
lake build Challenge Solution                 # prebuild: the sandbox has no network
lake test                                     # runs comparator on comparator.json
```

A successful run prints `Your solution is okay!`. Equivalently, invoke the binary directly:

```sh
.lake/packages/comparator/.lake/build/bin/comparator comparator.json
```

The whole library is cheap — `SZ/` builds in a few seconds on top of Mathlib — so a full run
costs little.

Each binary can be overridden by environment variable — `COMPARATOR_BIN`,
`COMPARATOR_LEAN4EXPORT`, `COMPARATOR_LANDRUN` — which is also how to substitute
comparator's `scripts/fake-landrun.sh` shim on a machine without Landlock. That shim does
**not** sandbox anything; it still exercises the statement match, the axiom check and the
kernel replay, which are the three properties that matter for a self-audit.

## A note on the sandbox

Comparator's threat model targets an *adversarial* solution: it sandboxes every build with
`landrun` and, for full hardening against a known landrun escape (fixed in Linux 7.1), asks
to be wrapped in

```sh
systemd-run --property=RestrictAddressFamilies=~AF_UNIX --user --pty -E PATH="$PATH" \
  --working-directory "$(pwd)" -- bash -c 'lake test'
```

Here the solution is our own code, so the sandbox is belt-and-braces; the load-bearing
guarantees are the statement match, the axiom check, and the independent kernel replay.

## References

* **[Dub06EO]** A. Dubickas, *Even and odd integral parts of powers of a real number*,
  Glasgow Math. J. **48** (2006) 331–336.
* **[DubA06]** A. Dubickas, *On the limit points of the fractional parts of powers of Pisot
  numbers*, Arch. Math. (Brno) **42** (2006) 151–158.
* **[Mah68]** K. Mahler, *An unsolved problem on the powers of 3/2*, J. Austral. Math. Soc.
  **8** (1968) 313–321.
* **[Tij72]** R. Tijdeman, *Note on Mahler's 3/2-problem*, K. Norske Vidensk. Selsk. Skr.
  **16** (1972) 1–4.
