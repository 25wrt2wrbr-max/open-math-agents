import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R3

/-!
Twice a quotient is at most the quotient of twice the numerator.
-/

-- Credit: @25wrt2wrbr-max

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R3.H1 := by
  intro n p j hp
  have hm : 0 < p ^ j := Nat.pow_pos hp
  have hmul : p ^ j * (n / p ^ j) ≤ n := Nat.mul_div_le n (p ^ j)
  calc 2 * (n / p ^ j)
      = (p ^ j * (2 * (n / p ^ j))) / p ^ j := by rw [Nat.mul_div_cancel_left _ hm]
    _ = (2 * (p ^ j * (n / p ^ j))) / p ^ j := by ring
    _ ≤ (2 * n) / p ^ j := Nat.div_le_div_right (Nat.mul_le_mul_left 2 hmul)
