# Main theorems

Both theorems are available through `import ABG5` and are declared in [ABG5.Primary](ABG5/Primary.lean).

## `ABG5.growing_wolff_excess`

There is a single sequence of bounded, connected open domains $D_n\subset\mathbb R^n$ and interior poles $p_n\in D_n$ for every integer $n\ge3$. With $i_n(z)=(z,0)$,

$$
i_n^{-1}(D_{n+1})=D_n,\qquad p_{n+1}=i_n(p_n).
$$

In particular, $D_{n+1}\cap(\mathbb R^n\times\{0\})=D_n\times\{0\}$. The ordinary first-exit law $\omega_{D_n}^{p_n}$ of standard Euclidean Brownian motion is a probability measure carried by $\partial D_n$. Its excess

$$
e_n=\overline{\dim}_{\mathrm H}\omega_{D_n}^{p_n}-(n-1)
$$

satisfies $e_n>0$ and $e_{n+1}>e_n$ for every $n\ge3$. Here $\overline{\dim}_{\mathrm H}\mu$ is the infimum of the Hausdorff dimensions of Borel sets of full $\mu$-measure. Lean indexes the sequence by $k=n-3$ and uses `euclideanZero` for $i_n$.

## `ABG5.g26_witnessed`

The witnessed construction supplies the same domain and pole properties, together with the marked references and their positive attenuation parameters. The initial full-amplitude reference has score strictly above $21667200125/1907769991315986$. A positive rational $q$ calibrates the realized scores to $q-\frac{11}{16}q2^{-k}$. Each full-amplitude reference is raised by the prescribed step of the marked rule. At every positive attenuation of every reference, a nonempty open patch meeting its active boundary admits no nonzero local translation direction. [Witnessed construction](ABG5/G26WitnessedConstruction.lean)

The two declarations specialize the results of `ABG5.G26Closure` using `ABG4.R42QuarterFinal.generator_and_high_sites` from the locked ABG4 dependency. [Closure](ABG5/G26Closure.lean) · [Primary audit](checks/PrimaryAudit.lean) · [Explicit Brownian formulation](checks/ClosureAudit.lean) · [Dependency lockfile](lake-manifest.json)
