# How the proof works

[Paper](../manuscript/EC2_PROOF.pdf) · [Equation index](CLAIM_MAP.md) · [Lean statements](ROOT_READBACK.md)

Consider a pure state on $AA'BB'$ with $A$ and $B$ qubits. Across the cut $AA':BB'$ its coefficient matrix has four blocks, one for each pair of local qubit outcomes. Measuring those qubits gives an ensemble for $A'B'$. The average entanglement of the ensemble bounds $E_F(A':B')$ from above. How much larger must the entanglement across the original cut be?

Two lemmas supply the answer. The first turns a symmetry of the four outcome probabilities into an entropy gain. The second chooses the local bases so that the gain is at least $E_F(A:B)$. All entropies below are in bits unless a natural logarithm is indicated.

## Choosing the measurement

Let $\rho$ be the marginal on $AB$. Fix any pair of marginal eigenaxes $n,m$. For a maximally mixed marginal every axis is allowed. Measure along unit vectors $u\perp n$ and $v\perp m$. Each local outcome is then uniform. With $T$ the spin correlation matrix and $\kappa=u^T T v$, the joint distribution is

$$
(p_{ij})=\frac14\begin{pmatrix}1+\kappa&1-\kappa\\1-\kappa&1+\kappa\end{pmatrix}.
$$

Lemma 2 gives $C(\rho)\leq\max |u^T T v|$. Compactness gives a maximizer, and reversing one direction if necessary makes $\kappa$ equal to that maximum. The [measurement construction](../EC2/MeasurementExact.lean) uses the same bases for the probabilities in (23) and both inequalities in (24).

The proof of Lemma 2 has three steps.

1. **Rank at most two.** The kernel contains a product vector. Local unitaries and a change of purification basis give the [two-column form](../EC2/CanonicalForm.lean#L98) of (14). In the unnormalized coordinates of (16)–(18), the transverse part of the correlation matrix agrees with $D=\operatorname{diag}(c,-c,N)$, where $c=2Lt$ and $N$ is the trace. For $c>0$ choose a unit vector $v$ perpendicular to both $m$ and $Dn$. Then $Dv$ is perpendicular to $n$ and has length at least $c$. The choice $u=Dv/\lVert Dv\rVert$ gives (19). The [rank-two argument](../EC2/ConcurrenceRankTwo.lean) uses the column ensemble to bound concurrence by $c/N$. The [exact spin-flip calculation](../EC2/CanonicalExact.lean#L40) proves equality, including $c=0$.
2. **Extreme points.** In the marginal eigenbases the maximum is $2(|w|+|z|)$, where $w,z$ are the antidiagonal entries in (20). Local phases make them real and nonnegative. On this compact convex slice the maximum becomes linear. A state of rank $q\ge3$ admits $q^2$ real parameters for Hermitian perturbations on its support. Away from $w=z=0$, at most eight constraints are active. A [two-sided perturbation](../EC2/ConcurrencePerturbation.lean#L104) excludes such a state from the extreme points.
3. **The zero face and convexity.** When $w=z=0$, local phases make the state real. The paper uses the [spectral trace bound](../EC2/RealRoot.lean#L54) in (22). The [all-rank proof](../EC2/ConcurrenceFull.lean) uses a [product-state decomposition](../EC2/ConcurrenceZeroFacePhase.lean#L29) on this face and continuity on the closed convex hull of the extreme points. The [finite convex combination](../EC2/ExtremeReadback.lean#L156) and the two inequalities following (22) are also proved separately.

## Entropy of the four blocks

Write $M$ for the normalized coefficient matrix and set $x=p_{00}+p_{11}$ and $y=p_{01}+p_{10}$. The measurement gives $x-y=\kappa$. Split $M=X+Y$ into its block diagonal and block antidiagonal parts. Changing signs in one block row and one block column turns $M$ into $X-Y$ without changing its singular values.

The Schatten–Hanner inequality now bounds $2\lVert M\rVert_q^q$ for every real $q\ge2$, with equality at $2$. Comparing right derivatives at that point brings in the entropies of the normalized Gram matrices. The [derivative calculation](../EC2/BlockExact.lean) treats coincident norms, where the derivative of the absolute-difference term is zero. The direct-sum entropy identity then gives

$$
S(MM^\dagger)\ge W(|x-y|)+\sum_{ij}p_{ij} S(\phi_{ij,A'}),
\qquad W(t)=h_2\!\left(\frac{1+\sqrt{1-t^2}}2\right).
$$

Here $\phi_{ij}$ is the normalized block vector for a nonzero outcome. Zero-probability outcomes contribute zero. For [general weights](../EC2/BlockGeneral.lean), the right side has the additional term $H(p_{00},p_{01},p_{10},p_{11})-h_2(x)-1$. The symmetry of the measurement distribution makes this term vanish because the outcome is uniform within each parity class of positive probability.

## From one pure state to all tensor powers

Since $W$ is increasing, the first term is at least $W(C(\rho))=E_F(\rho)$. The [block ensemble](../EC2/BlockEnsemble.lean) has the auxiliary marginal as its mixture. Its average marginal entropy is therefore at least $E_F(A':B')$. Together these give (25).

For a mixed state, apply (25) to each member of a pure-state decomposition. The measurement bases may vary from one member to the next. Only the marginal entanglements enter the resulting inequality. Convexity on each marginal and the infimum over ensembles give [strong superadditivity](../EC2/ClosedCore.lean#L69).

For a product state this is one direction of additivity. [Products of nearly optimal ensembles](../EC2/ConvexRoofProduct.lean#L116) supply the other. Iteration gives (3) for every positive integer and hence the [limit of formation per copy](../EC2/ClosedCore.lean#L87).

## From tensor powers to operational cost

The paper applies the [regularization theorem of Hayden, Horodecki and Terhal](https://arxiv.org/abs/quant-ph/0008134). The Lean proof obtains the cost directly for two-qubit states. It then compares the cost with the tensor-power limit to prove [the two-qubit regularization identity](../EC2/ACost.lean).

For each block length $N$, a [finite adaptive LOCC protocol](../EC2/ConsequencesLOCC.lean) starts with $k_N$ Bell pairs. Each local Kraus instrument is complete, and the outcome selects the next operation. The output sums all branches. The number of rounds may depend on $N$. A rate $R$ is achievable if $k_N/N\to R$ and the trace distance from the output to $\rho^{\otimes N}$ tends to zero.

**Converse.** Starting with $k$ Bell pairs, induction on the protocol gives an output ensemble of Schmidt ranks at most $2^k$. Hence [the formation of the output](../EC2/ARankEntropy.lean) is at most $k$ bits. Fix $r<E_F(\rho)$. Continuity on the two-qubit space gives a neighborhood of $\rho$ on which formation is at least $r$. If the output is sufficiently close to $\rho^{\otimes N}$, every one-copy marginal lies in this neighborhood by contraction of trace distance. Repeated use of (1) gives $Nr\le k$. The [same error threshold](../EC2/AConverse.lean#L39) works for every block length.

**Achievability.** Choose $E_F(\rho)<R\le1$ and a finite ensemble of mean entropy $c<R\ln 2$ in nats. Sample the ensemble label and then a Schmidt outcome with conditional probability $p$. Let $V$ be the variance of $-\ln p$. For $N$ independent copies the mean and variance are $Nc$ and $NV$. Set $k=\lceil RN\rceil$ and retain the Schmidt weights of each product vector that are at least $2^{-k}$. At most $2^k$ survive. Normalize the retained part, using a product vector if the retained mass is zero. The resulting mixture has an explicit [one-message preparation protocol](../EC2/APrepare.lean). Alice's measurement outcome specifies the ensemble label, a cyclic shift and a sign pattern. Averaging over signs cancels off-diagonal terms and averaging over shifts equalizes the diagonal, giving completeness. Bob applies the corresponding isometry.

[Truncation](../EC2/ATruncate.lean) and the [second-moment bound](../EC2/AVariance.lean) give the following [error estimate](../EC2/ADirect.lean#L68) for the output $Y$.

$$
T(Y,\rho^{\otimes N})\le
\sqrt{\frac{2V}{N(R\ln2-c)^2}}.
$$

Rate one admits exact preparation. A [diagonal choice of protocols](../EC2/Rate.lean#L66) attains the minimum rate itself. The [fidelity bounds](../EC2/HHMetric.lean#L28) give equivalent vanishing-error criteria in varying dimensions. The same minimum holds for the [closure of reachable outputs and the two-tolerance Bures criterion](../EC2/OperationalLimits.lean).

## Two ingredients proved in Lean

### Rectangular Schatten–Hanner inequality

The proof of (6) uses the positive measure construction of [Heinävaara](https://arxiv.org/abs/2310.03227) and the enlarged matrix pencil in [Chen](https://hexagonmath.org/2611.01228v1). The key is to use **one measure for four directions**. For a Hermitian pair $A,B$ whose nonzero real linear combinations are invertible, the [plane density](../EC2/HPlane.lean) has moments in the directions $x,y,x+y,x-y$ proportional to the Schatten moments of $A,B,A+B,A-B$, with the same positive factor.

For positive $a,b$, the [scalar bound](../EC2/HScalar.lean) supplies coefficients $u,v$ such that

$$
|x+y|^q+|x-y|^q\le u|x|^q+v|y|^q
$$

with equality at $(a,b)$. Taking $a,b$ to be the two Schatten norms and [integrating](../EC2/HRegular.lean) gives the matrix inequality. The crucial [projection calculation](../EC2/HProjection.lean) factors logarithmic determinants along lines, integrates first over a [finite strip](../EC2/HStrip.lean) and [passes to the limit](../EC2/HLimit.lean). For $x\ne 0$ the resulting projection of the density $I_{A,B}$ is

$$
\int_{\mathbb R} I_{A,B}(x,y)\,dy =
4K\sum_i \max\left\{\frac{1}{|x|}-\frac{1}{|\lambda_i(A)|},0\right\},
$$

where $K$ is a positive universal constant. Multiplying by $|x|^q$ and scaling $x$ by each eigenvalue modulus gives the [moment](../EC2/HMoments.lean) $C_q\sum_i|\lambda_i(A)|^q$. Swaps and shears give the other three moments with the same $C_q$, which cancels upon integration.

[Enlarging the pencil](../EC2/HExtension.lean) and taking a limit removes the invertibility hypothesis. Finally, the Hermitian dilation of a [rectangular matrix](../EC2/HRect.lean) doubles the multiplicity of each nonzero singular value. The common factor of two cancels in (6).

### Wootters' formulas

Concurrence and entanglement of formation have [separate convex-roof definitions](../EC2/Semantics.lean). For an ensemble with subnormalized columns $Z$, write $\rho=ZZ^\dagger$ and $J=\sigma_y\otimes\sigma_y$. The average pure-state concurrence is the sum of the moduli of the diagonal entries of $Z^TJZ$. A [Takagi factorization](../EC2/WTakagi.lean) relates this matrix to the [spin-flip spectrum](../EC2/WSpectrum.lean) and gives the [lower bound](../EC2/WLower.lean) for every ensemble.

For the reverse inequality, start with $Z=\sqrt{\rho}$ and apply a unitary change of columns that puts $Z^TJZ$ in Takagi diagonal form. The aim is to give every positive-weight member the same concurrence. When the spectral formula gives zero, [phases forming a closed polygon](../EC2/WPolygon.lean) yield a zero-concurrence ensemble. In the positive case let $d_1\ge d_2\ge d_3\ge d_4$ be the spin-flip roots. Multiply the last three columns by $i$ so that $Z^TJZ$ is diagonal with entries $d_1,-d_2,-d_3,-d_4$ and let $c$ be their sum. The real symmetric matrix

$$
Z^TJZ-c\,\operatorname{Re}(Z^\dagger Z)
$$

has trace zero. An [orthogonal change of basis](../EC2/WHollow.lean) makes every diagonal entry zero. Thus each transformed column has spin-flip pairing equal to $c$ times its squared norm. After normalization [all positive-weight columns have concurrence](../EC2/WEqualize.lean) $c$.

Convexity of $W$ and the pure-state entropy formula then give [Wootters' two identities](../EC2/Wootters.lean). The [ordered-root formula](../EC2/SpectralReadback.lean#L50) expresses the final cost directly in terms of the spectrum of $\rho\widetilde\rho$.
