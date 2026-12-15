-- trureturing-ref: e6b7d56fa9559f9bb69902f93f2128ae2324009c
import Target
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.BlowupLowerBound

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨coloring, avoids⟩ :=
    D5.S3.Combinatorics.Graph.BalancedDoubleStars.exists_no_spanning_copy 11 (by decide)
  obtain ⟨omitted, copy, covers⟩ := h coloring
  refine avoids ⟨omitted, copy, SimpleGraph.map_le_iff_le_comap.mpr ?_⟩
  have frozen := SimpleGraph.map_le_iff_le_comap.mp covers
  intro u v adjacent
  apply frozen
  rcases u with (u | (u | u)) <;> rcases v with (v | (v | v))
  all_goals exact adjacent
