-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Quantum.Measurements.CliffordJointMeasurability.McNultyPathRobustness

open D5.S3.Quantum.Measurements.CliffordJointMeasurability

private theorem mcnulty_to_realization {m d : ℕ} {G : SimpleGraph (Fin m)}
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : McNultyPathTarget.Realization G A) :
    CliffordPathRealizations.Realization G A :=
  ⟨hA.dimension_pos, hA.hermitian, hA.square, hA.adjacent, hA.nonadjacent⟩

private theorem mcnulty_noisy_eq {m d : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (η : ℝ) (v : Fin m) :
    McNultyPathTarget.noisyObservable A η v = CliffordPathRealizations.noisyObservable A η v := by
  change _ =
    (((1 - (1 - η) - 0 : ℝ) : ℂ) • A v +
      (((1 - η) / (d : ℝ) : ℝ) : ℂ) • ((A v).trace • (1 : Matrix (Fin d) (Fin d) ℂ)) +
      ((0 : ℝ) : ℂ) • Matrix.diagonal (fun i => A v i i))
  simp [McNultyPathTarget.noisyObservable, sub_sub_cancel]

private theorem mcnulty_jm_iff {m d : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (η : ℝ) :
    McNultyPathTarget.JM A η ↔ CliffordPathRealizations.JM A η := by
  simp only [McNultyPathTarget.JM, CliffordPathRealizations.JM, McNultyPathTarget.effect,
    CliffordPathRealizations.effect, mcnulty_noisy_eq]

private theorem mcnulty_from_greatest {m d n : ℕ} {A : Fin m → Matrix (Fin d) (Fin d) ℂ}
    (h : IsGreatest {η : ℝ | η ∈ Set.Icc 0 1 ∧ CliffordPathRealizations.JM A η}
      (CliffordPathRealizations.visibility n)) :
    IsGreatest {η : ℝ | η ∈ Set.Icc 0 1 ∧ McNultyPathTarget.JM A η}
      (McNultyPathTarget.visibility n) := by
  simpa only [mcnulty_jm_iff, McNultyPathTarget.visibility, CliffordPathRealizations.visibility] using h

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  have h := McNultyPathRobustness.result n hn
  refine ⟨?_, ?_, ?_⟩
  · intro d A hA
    exact mcnulty_from_greatest (h.1 d A (mcnulty_to_realization hA))
  · intro d A hA
    exact mcnulty_from_greatest (h.2.1 d A (mcnulty_to_realization hA))
  · intro d A hA
    exact mcnulty_from_greatest (h.2.2 d A (mcnulty_to_realization hA))
