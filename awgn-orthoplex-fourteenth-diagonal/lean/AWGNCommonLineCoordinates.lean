import AWGNSecondExteriorPolarLine
import AWGNProjectionVanishing

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_sub basisVec)

/-- Recover a common scalar representation from an exact rank-one Gram
factorization, including the degenerate all-zero family. -/
theorem rank_one_gram_common_vectors {a : Type} {d : Nat} (f : a→Fin d→R) (c : a→R)
    (H : ∀ i j,dot (f i) (f j)=c i*c j) (e : Fin d→R) (ep : 0<dot e e) :
    ∃ x : Fin d→R, ∃ z : a→R,0<dot x x ∧ ∀ i j,f i j=z i*x j := by
  classical
  by_cases S : ∃ i,c i≠0
  · obtain ⟨k,hk⟩ := S
    let x := f k
    have hp : 0<c k*c k := by
      by_cases hp : 0<c k
      · exact AwgnFieldToolkit.mul_pos hp hp
      · have hz : 0< -(c k) := by grind only
        have H := AwgnFieldToolkit.mul_pos hz hz
        grind only
    have xp : 0<dot x x := by dsimp [x];rw [H];exact hp
    let z := fun i=>c i/c k
    have zs i : z i*c k=c i := AwgnFieldToolkit.div_mul_cancel hk
    refine ⟨x,z,xp,fun i j=>?_⟩
    have exactsq : dot (fun l=>f i l-z i*x l) (fun l=>f i l-z i*x l)=0 := by
      let T := fun l=>f i l-z i*x l
      let Y := fun l=>z i*x l
      have G : dot T T=(dot (f i) (f i)-dot (f i) Y)-(dot Y (f i)-dot Y Y) := by
        calc
          dot T T = dot T (f i)-dot T Y := dot_sub _ _ _
          _ = _ := by rw [dot_comm T (f i),dot_comm T Y];simp only [T,Y,dot_sub]
      rw [G]
      dsimp only [Y]
      simp only [dot_scale_right_real,dot_scale_left_real,x,H]
      have E := congrArg (fun v:R=>v*c i) (zs i)
      have F := congrArg (fun v:R=>v*(z i*c k)) (zs i)
      grind only
    have E := AwgnFieldProjection.dot_self_eq_zero _ exactsq j
    grind only
  · refine ⟨e,fun _=>0,ep,fun i j=>?_⟩
    have E : c i=0 := Classical.byContradiction (fun h=>S ⟨i,h⟩)
    have J := H i i
    rw [E,AwgnFieldToolkit.zero_mul] at J
    rw [AwgnFieldToolkit.zero_mul]
    exact AwgnFieldProjection.dot_self_eq_zero _ J j

/-- The common normal space of two nonzero orthogonal reference vectors
in three available dimensions gives an exact rank-one representation. -/
theorem two_normal_references_force_common_line {n : Nat} {a : Type}
    (W : Fin n→Fin (n+3)→R) (Rot : FixedOrthogonalMap (n+3))
    (rot : ∀ i,Rot.run (W i)=basisVec (Fin.castAdd 3 i))
    (e q : Fin (n+3)→R) (ep : 0<dot e e) (qp : 0<dot q q)
    (eN : ∀ i,dot (W i) e=0) (qN : ∀ i,dot (W i) q=0) (eq : dot e q=0)
    (z : a→Fin (n+3)→R) (zN : ∀ k i,dot (W i) (z k)=0)
    (ze : ∀ k,dot e (z k)=0) (zq : ∀ k,dot q (z k)=0) :
    ∃ x : Fin (n+3)→R, ∃ u : a→R,0<dot x x ∧ ∀ i j,z i j=u i*x j := by
  let E := Rot.run e
  let Q := Rot.run q
  let Z := fun k=>Rot.run (z k)
  have head (v : Fin (n+3)→R) (vN : ∀ i,dot (W i) v=0) i :
      Rot.run v (Fin.castAdd 3 i)=0 := by
    have H := Rot.dot_preserve (W i) v
    rwa [rot,dot_comm (basisVec _),basis_dot,vN] at H
  have Qh : InCommonNormalPlane E Q := ⟨head _ qN,by dsimp [E,Q];rw [Rot.dot_preserve,eq]⟩
  have Zh k : InCommonNormalPlane E (Z k) := ⟨head _ (zN k),by dsimp [E,Z];rw [Rot.dot_preserve,ze k]⟩
  have QZ k : dot Q (Z k)=0 := by dsimp [Q,Z];rw [Rot.dot_preserve,zq k]
  obtain ⟨C,H⟩ := compress_fixed_common_normal_plane E (head _ eN) (by dsimp [E];rwa [Rot.dot_preserve])
  obtain ⟨F,J⟩ := exact_hyperplane_compression (C Q) (by rwa [H Q Q Qh Qh,Rot.dot_preserve])
  let u := fun i=>F (C (Z i)) 0
  have G i j : dot (z i) (z j)=u i*u j := by
    have W k : dot (C Q) (C (Z k))=0 := (H Q (Z k) Qh (Zh k)).trans (QZ k)
    have T := J (C (Z i)) (C (Z j)) (W i) (W j)
    rw [H _ _ (Zh i) (Zh j),Rot.dot_preserve] at T
    unfold dot at T
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at T
    exact T.symm
  exact rank_one_gram_common_vectors z u G e ep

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
