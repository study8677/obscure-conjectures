import AWGNTwelfthCompactPlaneWithGuardRoutes
import AWGNMinimalNonacutePositiveCircuit
import AWGNTargetDotEdgesInjectiveLift
import AWGNGuardFullNormalSpanning

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 13000000 in
theorem compact_normal_codim_no_extra_guards {n m d : Nat}
    (W : Fin n→Fin (n+d)→R) (WI : CoordinateIndependent W)
    (Raw Pr : Nat→Fin m→Fin (n+d)→R) (K : R)
    (w : Nat→Fin m→R) (g : Fin m→R) (V : Fin m→Fin (n+d)→R)
    (wn : ∀ i j,dot (W j) (V i)=0)
    (wp : ∀ t i,0<w t i)
    (nz : ∀ i,g i=0→∃ j,V i j≠0)
    (wl : ∀ i,RealConverges (fun t=>w t i) (g i))
    (vl : ∀ i j,RealConverges (fun t=>w t i*Pr t i j) (V i j))
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Pr t i) (Pr t j)) K) :
    HasTargetDotEdges (m-d) Raw ∨
    ∃ (a : Nat) (I : Fin (a+1)→Fin m) (c : Fin (a+1)→R),
      1≤a ∧ a≤d ∧ Function.Injective I ∧ (∀ i,g (I i)=0) ∧
      (∀ i,0<c i) ∧ coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) ∧
      (a=d→∀ j,(∀ i,I i≠j)→0<g j ∧ V j=(fun _=>0) ∧ ∀ k,RealConverges (fun t=>Pr t j k) 0) := by
  classical
  have g0 i : 0≤g i := limit_preserves_le _ _ _ _ (limit_const 0) (wl i) ⟨0,fun t _=>le_of_lt (wp t i)⟩
  have pol (i j : Fin m) (ne : i≠j) (iz : g i=0) : dot (V i) (V j)≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Pr t i) (fun t=>Pr t j)
      (fun t=>w t i) (fun t=>w t j) K (g i) (g j) (V i) (V j) (rel i j ne)
      (fun t=>le_of_lt (wp t i)) (fun t=>le_of_lt (wp t j))
      (wl i) (wl j) (by rw [iz,AwgnFieldToolkit.zero_mul]) (vl i) (vl j)
  obtain ⟨z,b,size,J,B,Ji,Bi,Jz,Bp,_cover⟩ := split_nonnegative_family_weights g g0
  let D := fun i=>V (J i)
  have dn i j : dot (W j) (D i)=0 := wn (J i) j
  have off i j (ne : i≠j) : dot (D i) (D j)≤0 := pol _ _ (fun eq=>ne (Ji eq)) (Jz i)
  by_cases DI : CoordinateIndependent D
  · left
    have dz := AwgnFieldProjection.ambient_dimension_bound _
      (AwgnFieldProjection.independent_orthogonal_join W D WI DI (fun i j=>dn j i))
    change n+z≤n+d at dz
    let Y := fun i k=>V (B i) k/g (B i)
    have Yeq i : Y i=(fun j=>(1/g (B i))*V (B i) j) := by funext j;dsimp [Y];grind only
    have YL i j : RealConverges (fun t=>Pr t (B i) j) (Y i j) :=
      recovery_limit_when_weight_positive _ _ _ _ (Bp i) (wl _) (vl _ _)
    have yn j i : dot (W j) (Y i)=0 := by rw [Yeq,dot_scale_right_real,wn,AwgnFieldToolkit.mul_zero]
    have yp k i : dot (D k) (Y i)≤0 := by
      have ne : J k≠B i := by
        intro eq
        have p := Bp i
        rw [←eq,Jz] at p
        grind only
      have v := pol _ _ ne (Jz k)
      change dot (D k) (V (B i))≤0 at v
      rw [Yeq,dot_scale_right_real]
      have h := AwgnFieldToolkit.mul_le_mul_of_nonneg_left v (le_of_lt (inverse_positive_of_positive _ (Bp i)))
      rwa [AwgnFieldToolkit.mul_zero] at h
    have lim i j (ne : i≠j) : RealConverges (fun t=>dot (Raw t (B i)) (Raw t (B j))) (dot (Y i) (Y j)) :=
      relative_score_tail_limit (rel _ _ (fun e=>ne (Bi e))) (limit_dot _ _ _ _ (YL i) (YL j))
    have card : n+((d-z)+z)=n+d := by omega
    have target := finite_score_target_after_independent_polar_drop card W WI
      (fun t i=>Raw t (B i)) Y D yn (fun i j=>dn j i) DI off yp lim
    have eq : b-(d-z)=m-d := by omega
    rw [eq] at target
    exact target_dot_edges_injective_lift Raw B Bi target
  obtain ⟨a,I,c,lo,Ii,cp,cz,bas⟩ :=
    minimal_nonacute_positive_circuit D (fun i=>nz _ (Jz i)) off DI
  let J' := fun i=>J (I i)
  let C := fun k=>D (I (omitFamilyIndex 0 k))
  have CN := AwgnFieldProjection.independent_orthogonal_join W C WI (bas 0) (fun i j=>dn _ i)
  have ub := AwgnFieldProjection.ambient_dimension_bound _ CN
  change n+a≤n+d at ub
  have orth j (out : ∀ i,J' i≠j) i : dot (V (J' i)) (V j)=0 :=
    positive_dependency_polar_is_orthogonal (fun i=>V (J' i)) c cp cz (V j)
      (fun i=>pol _ _ (out i) (Jz (I i))) i
  refine Or.inr ⟨a,J',c,lo,by omega,(fun i j e=>Ii (Ji e)),(fun i=>Jz (I i)),cp,cz,bas,orth,?_⟩
  intro ad j out
  have xx : V j=(fun _=>0) := by
    subst a
    have r (i : Fin d) : dot (C i) (V j)=0 := orth j out (omitFamilyIndex 0 i)
    let M := joinVectors W C
    have hM i : dot (V j) (M i)=0 := by
      rw [dot_comm]
      exact Fin.addCases (motive:=fun i=>dot (M i) (V j)=0)
        (fun i=>by simpa only [M,joinVectors,Fin.addCases_left] using wn j i)
        (fun i=>by simpa only [M,joinVectors,Fin.addCases_right] using r i) i
    obtain ⟨c,eq⟩ := AwgnFieldProjection.basis_spans M CN (V j)
    have L := congrArg (dot (V j)) eq
    rw [AwgnFieldProjection.dot_coordinates] at L
    have zz : (fun i=>c i*dot (V j) (M i))=(fun _=>0) := by
      funext i
      rw [hM,AwgnFieldToolkit.mul_zero]
    rw [zz,AwgnFieldProjection.finSum_zero] at L
    exact funext (AwgnFieldProjection.dot_self_eq_zero _ L.symm)
  have gp : 0<g j := by
    have gg := g0 j
    apply Classical.byContradiction
    intro no
    have z : g j=0 := by grind only
    obtain ⟨l,nl⟩ := nz j z
    exact nl (congrFun xx l)
  refine ⟨gp,xx,fun k=>?_⟩
  have h := recovery_limit_when_weight_positive _ _ _ _ gp (wl j) (vl j k)
  have eq : V j k/g j=0 := by rw [congrFun xx k];grind only
  rwa [eq] at h

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
