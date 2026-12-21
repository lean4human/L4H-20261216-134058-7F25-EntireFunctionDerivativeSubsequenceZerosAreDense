import Target
import DenseProof

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨DZero.series 0,fun z => (DZero.deriv_series 0 z).differentiableAt,
    DZero.not_poly,?_⟩
  intro s hs
  rw [Metric.dense_iff]
  intro a ε he
  obtain ⟨N,hN⟩ := DZero.centers a ε he
  obtain ⟨m,z,hr,phase,near⟩ := hN (s N) (hs.id_le N)
  obtain ⟨w,hw,hz⟩ := DZero.close_zero (s N) m z hr phase
  refine ⟨_,near w hw,N,?_⟩
  rwa [DZero.iter]
