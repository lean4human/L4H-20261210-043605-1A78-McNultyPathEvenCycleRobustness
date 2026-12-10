import Mathlib

open scoped BigOperators ComplexOrder

/-- A finite-dimensional realization of an anticommutation graph. -/
structure McNultyPathTarget.Realization {m d : ℕ} (G : SimpleGraph (Fin m))
    (A : Fin m → Matrix (Fin d) (Fin d) ℂ) : Prop where
  dimension_pos : 1 ≤ d
  hermitian : ∀ v, (A v).IsHermitian
  square : ∀ v, A v * A v = 1
  adjacent : ∀ u v, u ≠ v → G.Adj u v → A u * A v = -(A v * A u)
  nonadjacent : ∀ u v, u ≠ v → ¬ G.Adj u v → A u * A v = A v * A u

/-- Trace-normalized noise as in Eq. (9). -/
noncomputable def McNultyPathTarget.noisyObservable {m d : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (η : ℝ) (v : Fin m) :
    Matrix (Fin d) (Fin d) ℂ :=
  (η : ℂ) • A v +
    (((1 - η) / (d : ℝ) : ℝ) : ℂ) • ((A v).trace • (1 : Matrix (Fin d) (Fin d) ℂ))

/-- The two effects of the noisy observable, with true denoting the plus sign. -/
noncomputable def McNultyPathTarget.effect {m d : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (η : ℝ) (v : Fin m) (s : Bool) :
    Matrix (Fin d) (Fin d) ℂ :=
  (1 / 2 : ℂ) • (1 + (if s then (1 : ℂ) else -1) • McNultyPathTarget.noisyObservable A η v)

/-- A positive normalized parent with both prescribed marginals at every vertex. -/
def McNultyPathTarget.JM {m d : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (η : ℝ) : Prop :=
  ∃ E : (Fin m → Bool) → Matrix (Fin d) (Fin d) ℂ,
    (∀ a, (E a).PosSemidef) ∧
    (∑ a, E a = 1) ∧
    ∀ v s, (∑ a ∈ Finset.univ.filter (fun a => a v = s), E a) = McNultyPathTarget.effect A η v s

noncomputable def McNultyPathTarget.visibility (n : ℕ) : ℝ :=
  (2 / (2 * (n : ℝ) + 2)) * (Real.sin (Real.pi / (2 * (n : ℝ) + 2)))⁻¹

/-- McNulty's Conjecture 1 in arXiv:2511.15954v1, p. 9. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ d : ℕ, ∀ A : Fin (2 * n) → Matrix (Fin d) (Fin d) ℂ,
      McNultyPathTarget.Realization (SimpleGraph.pathGraph (2 * n)) A →
        IsGreatest {η : ℝ | η ∈ Set.Icc 0 1 ∧ McNultyPathTarget.JM A η}
          (McNultyPathTarget.visibility n)) ∧
    (∀ d : ℕ, ∀ A : Fin (2 * n + 1) → Matrix (Fin d) (Fin d) ℂ,
      McNultyPathTarget.Realization (SimpleGraph.pathGraph (2 * n + 1)) A →
        IsGreatest {η : ℝ | η ∈ Set.Icc 0 1 ∧ McNultyPathTarget.JM A η}
          (McNultyPathTarget.visibility n)) ∧
    (∀ d : ℕ, ∀ A : Fin (2 * n + 2) → Matrix (Fin d) (Fin d) ℂ,
      McNultyPathTarget.Realization (SimpleGraph.cycleGraph (2 * n + 2)) A →
        IsGreatest {η : ℝ | η ∈ Set.Icc 0 1 ∧ McNultyPathTarget.JM A η}
          (McNultyPathTarget.visibility n))
