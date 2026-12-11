import AWGNTwelfthAfterFirstMixedNormalSupports
import AWGNStaticPolarTargetCast
import AWGNFiniteGuardSupportPartition

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

theorem split_nonnegative_family_weights {m : Nat} (g : Fin m→R) (g0 : ∀ i,0≤g i) :
    ∃ z b : Nat, z+b=m ∧ ∃ Z : Fin z→Fin m,∃ B : Fin b→Fin m,
      Function.Injective Z ∧ Function.Injective B ∧ (∀ i,g (Z i)=0) ∧ (∀ i,0<g (B i)) ∧
      ∀ j,(∃ i,Z i=j) ∨ (∃ i,B i=j) := by
  classical
  let L := List.ofFn (fun i : Fin m=>i)
  let p := fun i=>decide (0<g i)
  let S := L.filter p
  let T := L.filter (fun i=>!(p i))
  have LN : L.Nodup := AwgnFieldProjection.nodup_ofFn_injective _ (fun _ _ e=>e)
  have SN : S.Nodup := LN.filter _
  have TN : T.Nodup := LN.filter _
  have cnt : S.length+T.length=m := by
    simpa only [S,T,L,List.length_ofFn] using filter_lengths_partition p L
  refine ⟨T.length,S.length,by omega,T.get,S.get,nodup_list_get_inj TN,nodup_list_get_inj SN,?_,?_,?_⟩
  · intro i
    have h := (List.mem_filter.mp (T.get_mem i)).2
    have no : ¬0<g (T.get i) := by
      intro y
      change !decide (0<g (T.get i))=true at h
      rw [decide_eq_true y] at h
      cases h
    have ge := g0 (T.get i)
    grind only
  · exact fun i=>of_decide_eq_true (List.mem_filter.mp (S.get_mem i)).2
  · intro j
    have inL : j∈L := List.mem_ofFn.mpr ⟨j,rfl⟩
    by_cases jp : 0<g j
    · exact Or.inr (List.mem_iff_get.mp (List.mem_filter.mpr ⟨inL,decide_eq_true jp⟩ : j∈S))
    · exact Or.inl (List.mem_iff_get.mp (List.mem_filter.mpr ⟨inL,by
        change !decide (0<g j)=true
        rw [decide_eq_false jp]
        rfl⟩ : j∈T))

set_option maxHeartbeats 10000000 in
theorem compact_plane_with_one_guard_routes {n z b m : Nat} (_size : z+b=m)
    (W : Fin n→Fin (n+2)→R) (WI : CoordinateIndependent W)
    (G : Fin (n+2)→R) (Gp : 0<dot G G) (gn : ∀ j,dot (W j) G=0)
    (Raw Pr : Nat→Fin m→Fin (n+2)→R) (K : R)
    (w : Nat→Fin m→R) (g : Fin m→R) (V : Fin m→Fin (n+2)→R)
    (wn : ∀ i j,dot (W j) (V i)=0) (gv : ∀ i,dot G (V i)≤0)
    (wp : ∀ t i,0<w t i)
    (nz : ∀ i,g i=0→∃ j,V i j≠0)
    (wl : ∀ i,RealConverges (fun t=>w t i) (g i))
    (vl : ∀ i j,RealConverges (fun t=>w t i*Pr t i j) (V i j))
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Pr t i) (Pr t j)) K)
    (Z : Fin z→Fin m) (Zi : Function.Injective Z) (Zz : ∀ i,g (Z i)=0)
    (B : Fin b→Fin m) (Bi : Function.Injective B) (Bp : ∀ i,0<g (B i)) :
    let D : Fin (z+1)→Fin (n+2)→R := Fin.cases G (fun i=>V (Z i))
    HasTargetDotEdges (z+b-1) (fun t i=>Raw t (B i)) ∨
    ∃ (a : Nat) (I : Fin (a+1)→Fin (z+1)) (c : Fin (a+1)→R),
      Function.Injective I ∧ (∀ i,0<c i) ∧ coordinates (fun i=>D (I i)) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>D (I (omitFamilyIndex j i)))) ∧
      (∀ j i,dot (D (I i)) (V (B j))=0) ∧
      (∀ l, (∀ j,I j≠l)→∀ j,dot (D (I j)) (D l)=0) ∧
      (a=1 ∨ (a=2 ∧ (∃ i,I i=0) ∧ (∀ j,V (B j)=(fun _=>0)) ∧ ∀ l,∃ j,I j=l)) := by
  intro D
  have pol (i j : Fin m) (ne : i≠j) (iz : g i=0) : dot (V i) (V j)≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Pr t i) (fun t=>Pr t j)
      (fun t=>w t i) (fun t=>w t j) K (g i) (g j) (V i) (V j) (rel i j ne)
      (fun t=>le_of_lt (wp t i)) (fun t=>le_of_lt (wp t j))
      (wl i) (wl j) (by rw [iz,AwgnFieldToolkit.zero_mul]) (vl i) (vl j)
  have cross i j : Z i≠B j := by
    intro eq
    have p := Bp j
    rw [←eq,Zz] at p
    grind only
  have zz i j (ne : i≠j) := pol (Z i) (Z j) (fun e=>ne (Zi e)) (Zz i)
  have zb i j := pol (Z i) (B j) (cross i j) (Zz i)
  rcases remaining_guard_normal_plane_supports W WI G Gp gn (fun i=>V (Z i)) (fun i=>wn (Z i))
      (fun i=>nz _ (Zz i)) (fun i=>gv (Z i)) zz (fun i=>V (B i)) (fun i=>wn (B i))
      (fun i=>gv (B i)) zb with ⟨ind,le⟩|⟨a,I,c,ii,cp,cz,basis,pY,pD,shape⟩
  · left
    let Y := fun i j=>V (B i) j/g (B i)
    have Yeq i : Y i=(fun j=>(1/g (B i))*V (B i) j) := by funext j;dsimp [Y];grind only
    have YL i j : RealConverges (fun t=>Pr t (B i) j) (Y i j) :=
      recovery_limit_when_weight_positive _ _ _ _ (Bp i) (wl _) (vl _ _)
    have yn j i : dot (W j) (Y i)=0 := by rw [Yeq,dot_scale_right_real,wn,AwgnFieldToolkit.mul_zero]
    have dv k i : dot (D k) (V (B i))≤0 :=
      Fin.cases (motive:=fun k=>dot (D k) (V (B i))≤0) (gv (B i)) (fun k=>zb k i) k
    have yp k i : dot (D k) (Y i)≤0 := by
      rw [Yeq,dot_scale_right_real]
      have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (dv k i) (le_of_lt (inverse_positive_of_positive _ (Bp i)))
      rwa [AwgnFieldToolkit.mul_zero] at H
    have lim i j (ne : i≠j) : RealConverges (fun t=>dot (Raw t (B i)) (Raw t (B j))) (dot (Y i) (Y j)) :=
      relative_score_tail_limit (rel _ _ (fun e=>ne (Bi e))) (limit_dot _ _ _ _ (YL i) (YL j))
    have dn j i : dot (W j) (D i)=0 := Fin.cases
      (motive:=fun i=>dot (W j) (D i)=0) (gn j) (fun i=>wn (Z i) j) i
    have off (i j : Fin (z+1)) : i≠j→dot (D i) (D j)≤0 := by
      refine Fin.cases (motive:=fun i=>i≠j→dot (D i) (D j)≤0) ?_ ?_ i
      · exact Fin.cases (motive:=fun j=>(0:Fin (z+1))≠j→dot G (D j)≤0)
          (fun e=>(e rfl).elim) (fun j _=>gv (Z j)) j
      · intro i
        refine Fin.cases (motive:=fun j=>i.succ≠j→dot (V (Z i)) (D j)≤0) ?_ ?_ j
        · intro _
          rw [show D 0=G from rfl,dot_comm]
          exact gv (Z i)
        · exact fun j e=>zz i j (fun h=>e (congrArg Fin.succ h))
    have C : n+((1-z)+(z+1))=n+2 := by omega
    have eq : b-(1-z)=z+b-1 := by omega
    rw [←eq]
    exact finite_score_target_after_independent_polar_drop C W WI
      (fun t i=>Raw t (B i)) Y D yn dn ind off yp lim
  · refine Or.inr ⟨a,I,c,ii,cp,cz,basis,pY,pD,?_⟩
    rcases shape with pair|⟨triple,hit,y0,all⟩
    · exact Or.inl pair
    · exact Or.inr ⟨triple,hit,congrFun y0,all⟩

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
