import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory
open scoped BigOperators ENNReal

/-- The first `n` coordinates of the simplex for an alphabet of size `n + 1`. -/
def dattaSimplexCoords (n : ℕ) : Set (Fin n → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ 1}

/-- Recover the last simplex coordinate from the sum constraint. -/
def dattaSimplexPoint {n : ℕ} (u : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc u (1 - ∑ i, u i)

/-- The uniform simplex law in the coordinates of equation (3). -/
noncomputable def dattaSimplexLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  (n.factorial : ℝ≥0∞) • volume.restrict (dattaSimplexCoords n)

/-- Classical subentropy from equations (2), (4), and (20). -/
noncomputable def dattaClassicalSubentropy {n : ℕ} (p : Fin (n + 1) → ℝ) : ℝ :=
  (n + 1 : ℝ) *
    (∫ u, Real.negMulLog (∑ i, p i * dattaSimplexPoint u i) ∂dattaSimplexLaw n) -
    ∑ k ∈ Finset.Icc 2 (n + 1), (1 : ℝ) / k

/-- The conditional output probability at `j` given input `i` and simplex point `t`.
Subtraction on `Fin (n + 1)` is modulo the alphabet size. -/
def dattaCyclicChannel {n : ℕ} (t : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) : ℝ :=
  t (j - i)

/-- Shannon entropy in nats of a probability vector on the channel alphabet. -/
noncomputable def dattaShannonEntropy {n : ℕ} (q : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j, Real.negMulLog (q j)

/-- Mutual information with the output `(T,Y)`. Independence of `T` and the input
gives the average of `H(Y | T=t) - H(Y | X,T=t)`. -/
noncomputable def dattaChannelMutualInformation {n : ℕ} (p : Fin (n + 1) → ℝ) : ℝ :=
  ∫ u,
    dattaShannonEntropy (fun j => ∑ i, p i * dattaCyclicChannel (dattaSimplexPoint u) i j) -
    ∑ i, p i * dattaShannonEntropy (dattaCyclicChannel (dattaSimplexPoint u) i)
    ∂dattaSimplexLaw n

/-- The operational interpretation in Section 2.6, equation (30). -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (p : Fin (n + 1) → ℝ),
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    dattaClassicalSubentropy p = dattaChannelMutualInformation p
