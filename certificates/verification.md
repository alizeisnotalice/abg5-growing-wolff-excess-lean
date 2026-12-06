# Lean verification

The source uses Lean 4.36.0. The package lock pins Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the ABG4 numerical seed package at `b15ef4231271a01a4eea7d9c0411398b16d07f26`. The companion commit supplies the exact rounded-generator and high-site theorem consumed by `ABG5.Primary`. [Toolchain](../lean-toolchain) · [Dependency lock](../lake-manifest.json) · [Endpoint declarations](../ABG5/Primary.lean)

## Production endpoint check

Lean compiled the unconditional endpoint against the verified production objects of the ABG4 seed. The primary audit printed the statements and transitive axiom sets for `ABG5.g26_witnessed` and `ABG5.growing_wolff_excess`. A separate audit wrote the embedding by appending a zero coordinate and wrote each measure as the first-exit law of Euclidean Brownian motion from the same bounded domain. It checked probability, frontier support, positive excess and strict increase in a single sequence for all dimensions starting at three. Both audit commands exited with status 0. The three primary axiom queries and the explicit first-exit query used only `propext`, `Classical.choice` and `Quot.sound`. [Primary outcome](primary-production-audit.txt) · [First-exit outcome](first-exit-production-audit.txt) · [Unconditional first-exit audit](../checks/ExplicitFirstExit.lean)

## Runnable example

The locked checkout built `ABG5.Example` and interpreted its `main` with `lake env lean --setup=.lake/Example.setup.json --run ABG5/Example.lean`. The printed values are four exact rational windows for the nested-box example. A separate exact rational check confirmed strict ordering inside and between consecutive windows. The actual harmonic-measure construction is supplied by the endpoint declarations. [Example code](../ABG5/Example.lean) · [Example output](example-output.txt)

## Locked geometry build

The locked checkout built `ABG5.Example` and `ABG5.G26Closure` with Lake in a separate 9,002-job build. Lean then compiled `checks/ClosureAudit.lean` with its Lake import configuration and reported only the three standard axioms for the two seed-conditional endpoints and the expanded first-exit statement. [Closure audit code](../checks/ClosureAudit.lean) · [Closure audit output](closure-locked-audit.txt)

## Full standalone build

On 7 December 2026, the locked checkout completed `lake --fail-fast build` with exit status 0 and 18,177 jobs. Lake restored cache artifacts matching the exact companion dependency and reused the checkout's completed geometry modules. The build compiled `ABG5.Primary` and the root module `ABG5`, including the unconditional growing-excess theorem. [Primary declarations](../ABG5/Primary.lean)
