-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S1.Words.Patterns.DerangementLimitsCofinal

open Filter Topology

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨L, hL, _, hmax⟩
  obtain ⟨C, l, hLl, hl, hnonempty, hlimit⟩ :=
    D5.S1.Words.Patterns.DerangementLimitsCofinal.exists_derangement_limit_between L hL
  have hattained : VatterDerangementLimit.Attained l := by
    let D : VatterDerangementLimit.PermClass := ⟨C.mem, C.downset⟩
    refine ⟨D, hnonempty, ?_⟩
    change Tendsto (D5.S1.Words.Patterns.DerangementRatioNonconvergence.ratio C) atTop (nhds l)
    exact hlimit
  exact (not_le_of_gt hLl) (hmax l hl hattained)
