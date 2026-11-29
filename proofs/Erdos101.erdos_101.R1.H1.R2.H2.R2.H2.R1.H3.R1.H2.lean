import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R1_H3_R1

/-!
Points with one fixed vertical coordinate lie on a horizontal line.
-/

-- Credit: @25wrt2wrbr-max

open EuclideanGeometry

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R1_H3_R1.H2 := by
  intro c S hS
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨!₂[0, c], !₂[1, 0], ?_⟩
  intro p hp
  refine ⟨p 0, ?_⟩
  ext i
  fin_cases i <;> simp [hS p hp]
