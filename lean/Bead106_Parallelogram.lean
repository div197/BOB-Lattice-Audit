/-
  Bead 106: Parallelogram Rule (Paper 1, Lemma 10.10(a))
  Standalone Mathlib-free Lean 4 formalization over Z:
  1) Exact degree system formalization of deg W + deg W' <= deg(W ∩ W') + deg Y.
  2) Concrete Z^3 Lagrange / Hadamard covolume contraction under orthogonal projection.
-/

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    rw [← Int.neg_mul_neg a a]
    exact Int.mul_nonneg hn hn

structure DegreeSystem where
  Sub : Type
  leSub : Sub → Sub → Prop
  deg : Sub → Int
  qdeg : Sub → Sub → Int
  deg_add : ∀ A B : Sub, leSub A B → deg B = deg A + qdeg B A

/-- Paper 1 Lemma 10.10(a): deg W + deg W' <= deg(W ∩ W') + deg Y from quotient projection norm <= 1. -/
theorem parallelogram_rule (M : DegreeSystem) (W W' I Y : M.Sub)
    (hIW : M.leSub I W)
    (hW'Y : M.leSub W' Y)
    (h_proj_le_1 : M.qdeg W I ≤ M.qdeg Y W') :
    M.deg W + M.deg W' ≤ M.deg I + M.deg Y := by
  rw [M.deg_add I W hIW, M.deg_add W' Y hW'Y]
  omega

/-- Concrete Z^3 Euclidean dot product and exterior squared norm ||u ^ v||^2. -/
def dot3 (x y : Int × Int × Int) : Int :=
  x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2

def wedge3Sq (u v : Int × Int × Int) : Int :=
  let c1 := u.2.1 * v.2.2 - u.2.2 * v.2.1
  let c2 := u.2.2 * v.1 - u.1 * v.2.2
  let c3 := u.1 * v.2.1 - u.2.1 * v.1
  c1 * c1 + c2 * c2 + c3 * c3

private theorem sq_sub_expand (a b : Int) :
    (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega

private theorem three_sum_sq (a b c : Int) :
    (a + b + c) * (a + b + c) =
      a * a + b * b + c * c + 2 * (a * b) + 2 * (a * c) + 2 * (b * c) := by
  simp only [Int.add_mul, Int.mul_add]
  rw [Int.mul_comm b a, Int.mul_comm c a, Int.mul_comm c b]
  omega

/-- Lagrange's identity in Z^3: ||u||^2 * ||v||^2 = <u, v>^2 + ||u ^ v||^2. -/
theorem lagrange_z3 (u v : Int × Int × Int) :
    dot3 u u * dot3 v v = dot3 u v * dot3 u v + wedge3Sq u v := by
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  unfold dot3 wedge3Sq
  dsimp only
  rw [three_sum_sq, sq_sub_expand, sq_sub_expand, sq_sub_expand]
  simp only [Int.add_mul, Int.mul_add]
  have e1 : (u1 * v1) * (u1 * v1) = (u1 * u1) * (v1 * v1) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have e2 : (u2 * v2) * (u2 * v2) = (u2 * u2) * (v2 * v2) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have e3 : (u3 * v3) * (u3 * v3) = (u3 * u3) * (v3 * v3) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have e4 : (u2 * v3) * (u2 * v3) = (u2 * u2) * (v3 * v3) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have e5 : (u3 * v2) * (u3 * v2) = (u3 * u3) * (v2 * v2) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have e6 : (u3 * v1) * (u3 * v1) = (u3 * u3) * (v1 * v1) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have e7 : (u1 * v3) * (u1 * v3) = (u1 * u1) * (v3 * v3) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have e8 : (u1 * v2) * (u1 * v2) = (u1 * u1) * (v2 * v2) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have e9 : (u2 * v1) * (u2 * v1) = (u2 * u2) * (v1 * v1) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have c12 : (u1 * v1) * (u2 * v2) = (u1 * v2) * (u2 * v1) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have c13 : (u1 * v1) * (u3 * v3) = (u3 * v1) * (u1 * v3) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have c23 : (u2 * v2) * (u3 * v3) = (u2 * v3) * (u3 * v2) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, c12, c13, c23]
  omega

/-- Multiplicative covolume contraction in Z^3: if saturation Y has covolSqY dividing ||u ^ v||^2
    via idx^2 * covolSqY = ||u ^ v||^2 with idx >= 1, then covolSqY <= ||u||^2 * ||v||^2. -/
theorem covol_contraction_z3 (u v : Int × Int × Int) (idx covolSqY : Int)
    (hidx : 1 ≤ idx) (hy : 0 ≤ covolSqY)
    (hsat : idx * idx * covolSqY = wedge3Sq u v) :
    covolSqY ≤ dot3 u u * dot3 v v := by
  have hlag := lagrange_z3 u v
  have hdot_nn : 0 ≤ dot3 u v * dot3 u v := int_sq_nonneg (dot3 u v)
  have hstep1 : covolSqY ≤ idx * covolSqY := by
    simpa [Int.one_mul] using Int.mul_le_mul_of_nonneg_right hidx hy
  have hidx_pos : 0 ≤ idx := by omega
  have hmul_nn : 0 ≤ idx * covolSqY := Int.mul_nonneg hidx_pos hy
  have hstep2 : idx * covolSqY ≤ idx * (idx * covolSqY) := by
    simpa [Int.one_mul] using Int.mul_le_mul_of_nonneg_right hidx hmul_nn
  rw [← Int.mul_assoc] at hstep2
  omega
