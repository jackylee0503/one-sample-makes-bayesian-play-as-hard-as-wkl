import Paper.Section1

/-! # Appendix B. Exact optimality -/

namespace Paper

open P4

/-- **Proposition B.1** and Remark 1.5. Without samples and without any error, the task is as hard as `WKL`. -/
theorem proposition_B_1 : SolProblem (names SampleFree) 0 ≡W WKL := by
  obtain ⟨E, K, _, H, -⟩ := ExactCells.main_result.1
  obtain ⟨E', K', H'⟩ := OneSampleSelectionIsWKLAtEverySmallTolerance.upper
  exact ⟨⟨E', K', H' (names SampleFree) (fun _ h => h.1.valid) 0 le_rfl⟩, ⟨E, K, names_sampleFree ▸ H⟩⟩

end Paper
