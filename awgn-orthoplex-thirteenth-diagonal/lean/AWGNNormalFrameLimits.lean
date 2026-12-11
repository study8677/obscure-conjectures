import AWGNNormalPlaneOrthogonalFrame

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot matVec basisVec)

theorem normal_graph_tends_fixed_tail {m g : Nat} (A : Nat→Fin m→Fin (m+g)→R)
    (hA : ∀ i j,RealConverges (fun t=>A t i j) (basisVec (Fin.castAdd g i) j))
    (h : ∀ t,TrivialKernel (normalHead (A t))) (w : Fin g→R) :
    ∀ j,RealConverges (fun t=>normalGraph (A t) (h t) w j) (Fin.addCases (fun _ : Fin m=>0) w j) := by
  have head i j : RealConverges (fun t=>normalHead (A t) i j) (eye m i j) := by
    have E : basisVec (Fin.castAdd g i : Fin (m+g)) (Fin.castAdd g j)=eye m i j := by
      have H : (Fin.castAdd g j : Fin (m+g))=Fin.castAdd g i ↔ j=i := by
        constructor
        · intro e; exact Fin.ext (congrArg (fun u : Fin (m+g)=>u.val) e)
        · intro e; rw [e]
      simp [basisVec,eye,H,eq_comm]
    have G := hA i (Fin.castAdd g j)
    rwa [E] at G
  have tail i j : RealConverges (fun t=>normalTail (A t i) j) 0 := by
    have ne : (Fin.natAdd m j : Fin (m+g))≠Fin.castAdd g i := by
      intro e
      have J := congrArg (fun v : Fin (m+g)=>v.val) e
      change m+j.val=i.val at J
      omega
    have H := hA i (Fin.natAdd m j)
    simp only [basisVec,ne,ite_false] at H
    exact H
  have RHS i : RealConverges (fun t=>normalTailRhs (A t) w i) 0 := by
    have G := limit_dot (fun t=>normalTail (A t i)) (fun _=>w) (fun _=>0) w
       (tail i) (fun j=>limit_const (w j))
    rw [AwgnFieldProjection.dot_comm (fun _=>0) w,AwgnFieldProjection.dot_zero_right] at G
    have J := limit_neg _ _ G
    have E : -(0:R)=0 := by grind
    rwa [E] at J
  have ht0 : TrivialKernel (eye m) := by
    intro v hv i
    rw [matVec_eye] at hv
    exact hv i
  have s := limit_linear_solutions (fun t=>normalHead (A t))
    (fun t=>normalTailRhs (A t) w) (fun t=>linearSolve (normalHead (A t)) (h t) (normalTailRhs (A t) w))
    (eye m) (fun _=>0) (fun _=>0) head RHS ht0 (matVec_eye _) ⟨0,fun t _=>linearSolve_spec _ _ _⟩
  intro j
  refine Fin.addCases (fun k=>?_) (fun k=>?_) j
  · simpa only [normalGraph,Fin.addCases_left] using s k
  · simpa only [normalGraph,Fin.addCases_right] using limit_const (w k)

theorem div_vanishing_denominator_tends_one (n d : Nat→R)
    (hn : RealConverges n 0) (hd : RealConverges d 1) :
    RealConverges (fun t=>n t/d t) 0 := by
  intro ε hε
  obtain ⟨A,ha⟩ := hn (ε/2) (by grind)
  obtain ⟨B,hb⟩ := hd (1/2) (by grind)
  refine ⟨A+B,fun t ht=>?_⟩
  have N := ha t (by omega)
  have D := hb t (by omega)
  have P : (1/2:R)<d t := by grind
  have E := AwgnFieldToolkit.div_mul_cancel (a:=n t) (show d t≠0 by grind)
  have G := AwgnFieldToolkit.mul_pos hε (show 0<d t-1/2 by grind)
  constructor
  · by_cases q : n t/d t-0<ε
    · exact q
    · have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_right
        (show ε≤n t/d t by grind) (show 0≤d t by grind)
      grind
  · by_cases q : 0-n t/d t<ε
    · exact q
    · have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_right
        (show n t/d t≤-ε by grind) (show 0≤d t by grind)
      grind

theorem normal_orthogonal_frame_tends_fixed_axes {m : Nat} (A : Nat→Fin m→Fin (m+2)→R)
    (hA : ∀ i j,RealConverges (fun t=>A t i j) (basisVec (Fin.castAdd 2 i) j))
    (h : ∀ t,TrivialKernel (normalHead (A t))) :
    (∀ j,RealConverges (fun t=>normalGraphX (A t) (h t) j)
       (Fin.addCases (fun _ : Fin m=>0) (basisVec (0:Fin 2)) j)) ∧
    (∀ j,RealConverges (fun t=>normalGraphY (A t) (h t) j)
       (Fin.addCases (fun _ : Fin m=>0) (basisVec (1:Fin 2)) j)) := by
  let X₀ : Fin (m+2)→R := Fin.addCases (fun _ : Fin m=>0) (basisVec (0:Fin 2))
  let Y₀ : Fin (m+2)→R := Fin.addCases (fun _ : Fin m=>0) (basisVec (1:Fin 2))
  have X := normal_graph_tends_fixed_tail A hA h (basisVec (0:Fin 2))
  have Y := normal_graph_tends_fixed_tail A hA h (basisVec (1:Fin 2))
  have E₁ : dot X₀ Y₀=0 := by
    unfold dot X₀ Y₀
    rw [AwgnFieldProjection.finSum_partition]
    simp only [Fin.addCases_left,Fin.addCases_right,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
    change dot (basisVec (0:Fin 2)) (basisVec (1:Fin 2))=0
    rw [basis_dot]
    simp [basisVec]
  have E₂ : dot X₀ X₀=1 := by
    unfold dot X₀
    rw [AwgnFieldProjection.finSum_partition]
    simp only [Fin.addCases_left,Fin.addCases_right,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
    change dot (basisVec (0:Fin 2)) (basisVec (0:Fin 2))=1
    rw [basis_dot]
    simp [basisVec]
  have N := limit_dot _ _ _ _ X Y
  have D := limit_dot _ _ _ _ X X
  change RealConverges _ (dot X₀ Y₀) at N
  change RealConverges _ (dot X₀ X₀) at D
  rw [E₁] at N
  rw [E₂] at D
  have slope := div_vanishing_denominator_tends_one _ _ N D
  refine ⟨X,fun j=>?_⟩
  have P := limit_mul _ _ _ _ slope (X j)
  have Q := limit_sub _ _ _ _ (Y j) P
  have E : Y₀ j-0*X₀ j=Y₀ j := by grind
  change RealConverges (fun t=>normalGraphY (A t) (h t) j) (Y₀ j-0*X₀ j) at Q
  rw [E] at Q
  exact Q

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
