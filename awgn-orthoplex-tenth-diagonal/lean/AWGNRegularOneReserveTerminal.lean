import AWGNRegularNextStageHistorical
import AWGNRegularPartialWithReserve

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos)

set_option maxHeartbeats 12500000 in
theorem regular_one_reserve_terminal {m n a h d k : Nat}
    (dim : d=n+(h+1)+1) (anchor : Fin a)
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WI : CoordinateIndependent W0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (E : Fin h→Fin d→R) (u v : Fin d→R) (EI : CoordinateIndependent (joinVectors E (fun _ : Fin 1=>u)))
    (EW : ∀ i j,dot (W0 i) (joinVectors E (fun _ : Fin 1=>u) j)=0)
    (vW : ∀ i,dot (W0 i) v=0) (vE : ∀ i,dot (joinVectors E (fun _ : Fin 1=>u) i) v=0)
    (vI : CoordinateIndependent (fun _ : Fin 1=>v))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin a→CentroidBlock m) (B C : CentroidBlock m)
    (sg : ∀ i,good (appendReservedOwner (appendReservedOwner A B) C i))
    (inj : Function.Injective (appendReservedOwner (appendReservedOwner A B) C))
    (F : Fin k→CentroidBlock m) (f : Fin k→Fin d→R) (fg : ∀ i,good (F i))
    (fd : ∀ i j,F i≠appendReservedOwner (appendReservedOwner A B) C j)
    (cover : ∀ i,(∀ j,o i≠appendReservedOwner (appendReservedOwner A B) C j)→∃ j,o i=F j)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fW : ∀ i j,dot (W0 i) (f j)=0) (fV : ∀ i,dot v (f i)=0)
    (fE : ∀ i j,dot (joinVectors E (fun _ : Fin 1=>u) i) (f j)=0)
    (s w q κ g N : Nat→R) (K H Q S G : R) (K0 : 0≤K) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (gp : ∀ t,0<g t)
    (qp : ∀ t,0<q t) (κp : ∀ t,0<κ t) (Np : ∀ t,0<N t) (gEq : ∀ t,g t=w t*N t)
    (sL : RealConverges s 0) (κL : RealConverges κ 0)
    (sw : RealConverges (fun t=>s t/w t) 0) (sn : RealConverges (fun t=>s t*N t) 0)
    (gap : RealConverges (fun t=>g t/q t) 0)
    (α α' : Nat→Fin a→R) (β : Nat→R) (D : Nat→Fin h→Fin a→R)
    (ap : ∀ t i,0<α t i) (ap' : ∀ t i,0<α' t i) (am : ∀ t,finSum (α t)=1) (bp : ∀ t,0<β t)
    (lo : ∀ t i,α t i≤2*α' t i) (hi : ∀ t i,α' t i≤2*α t i)
    (room : ∀ j i,∃ B:R,0≤B ∧ ∃ T,∀ t,T≤t→realAbs (D t j i/(g t*α t i))≤B)
    (x : Fin d→R) (c Cc : R) (cp : 0<c) (cp' : 0<Cc) (anti : x=(fun j=> -(Cc*v j))) :
    let AA := fun t i=>Z t (A i)
    let BB := fun t=>Z t B
    let CC := fun t=>Z t C
    let hw := fr.2.2.2.2.2.2.2.1
    let z := fun t=>compactSiteWeight (fun _ : Fin 1=>BB t) 0
    let zc := fun t=>compactSiteWeight (fun _ : Fin 1=>CC t) 0
    let NA := fun t i=>centroidRawProfile (AA t i)
    let active := appendReservedOwner A B
    let whole := appendReservedOwner active C
    let raw := fun t=>appendReservedOwner (α' t) (β t)
    let total := fun t=>finSum (raw t)
    let η := fun t i=>raw t i/total t
    let U := fun t=>coordinates (fun j=>Z t (active j)) (η t)
    let rate := fun t=>q t*total t
    let full := fun t=>appendReservedOwner (raw t) (zc t/q t)
    (∀ t i,0<η t i) → (∀ t,finSum (η t)=1) →
    (∀ i j,RealConverges (fun t=>coordinates (fun l=>orthogonalResidual (W t) (hw t) (AA t l)) (D t i) j) (E i j)) →
    (∀ j,RealConverges (fun t=>z t*BB t j) (u j)) →
    (∀ j,RealConverges (fun t=>zc t*CC t j) (v j)) →
    RealConverges z 0 → RealConverges zc 0 →
    RealConverges (fun t=>q t*β t/z t) c →
    (∀ j,RealConverges (fun t=>κ t*orthogonalResidual (W t) (hw t) (U t) j) (x j)) →
    RealConverges (fun t=>rate t/κ t) 0 →
    RealConverges (fun t=>κ t*zc t*(K-dot (U t) (CC t))) (-(dot x v)) →
    (∀ i,RealConverges (fun t=>s t/(g t*α t i)) 0) →
    (∀ i j,i≠j→(NestedPairCoarseGauges s (fun t=>full t i) (fun t=>full t j)
        (fun t=>centroidRawProfile (Z t (whole i))) (fun t=>centroidRawProfile (Z t (whole j)))) ∨
      (NestedDirectedSharpGauges s (fun t=>full t i) (fun t=>full t j) (fun t=>K-dot (Z t (whole i)) (Z t (whole j))))) →
    (∀ i,(∃ M : Nat→R,(∀ t,0≤M t) ∧ (∀ t,NA t i≤M t*(N t*α t i)) ∧
        RealConverges (fun t=>s t*s t*M t) 0) ∨
      (∃ z' : Nat→R,∃ C : R,0<C ∧ (∀ t,0<z' t) ∧ (∀ t,z' t*NA t i=1) ∧
        RealConverges (fun t=>s t/z' t) 0 ∧ RealConverges (fun t=>g t*α t i/z' t) C)) →
    ∃ J J' : Nat,∃ θ : Nat→Fin (a+2)→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges (k+1) (fun t=>Fin.cases
        (coordinates (fun i=>Z (t+J'+J) (whole i)) (θ t)) (fun i=>Z (t+J'+J) (F i))) := by
  intro AA BB CC hw z zc NA active whole raw total η U rate full hp hm EL uL vL zL zcL cal xL fine xC oldR ent oldFree
  let Head := joinVectors E (fun _ : Fin 1=>u)
  let V := fun _ : Fin 1=>v
  have Hd : Head=appendReservedOwner E u := rfl
  have HI := AwgnFieldProjection.independent_orthogonal_join Head V EI vI (fun i _=>vE i)
  have EW' i j : dot (W0 i) (joinVectors Head V j)=0 := by
    refine Fin.addCases (motive:=fun j=>dot (W0 i) (joinVectors Head V j)=0) ?_ ?_ j
    · intro j;simpa only [joinVectors,Fin.addCases_left,Head] using EW i j
    · intro j;simpa only [joinVectors,Fin.addCases_right,V] using vW i
  have FF i j : dot (joinVectors Head V i) (f j)=0 := by
    refine Fin.addCases (motive:=fun i=>dot (joinVectors Head V i) (f j)=0) ?_ ?_ i
    · intro i;simpa only [joinVectors,Fin.addCases_left,Head] using fE i j
    · intro i;simpa only [joinVectors,Fin.addCases_right,V] using fV j
  have zp t : 0<z t := compact_weight_positive _ _
  have zB t : z t*centroidRawProfile (BB t)=1 := compact_weight_profile_mass _ _
  have Bg : good B := by
    simpa only [whole,active,append_reserved_owner_left,append_reserved_owner_right] using
      sg (Fin.castAdd 1 (Fin.natAdd a (0:Fin 1)))
  have zr : RealConverges (fun t=>s t/z t) 0 := by
    have eq t : s t/z t=s t*centroidRawProfile (BB t) := by
      have E := AwgnFieldToolkit.div_mul_cancel (a:=s t) (show z t≠0 by have P:=zp t;grind only)
      have Q := AwgnFieldToolkit.div_mul_cancel (a:=1) (show z t≠0 by have P:=zp t;grind only)
      have Z := zB t
      grind only
    simpa only [eq] using fr.1 _ Bg
  let A0 := fun t i=>orthogonalResidual (W t) (hw t) (AA t i)
  let B0 := fun t=>orthogonalResidual (W t) (hw t) (BB t)
  have uW i : dot (W0 i) u=0 := by simpa only [joinVectors,Fin.addCases_right] using EW i (Fin.natAdd h (0:Fin 1))
  have uL' := raw_normal_compact_limit_preserved W W0 hw WI WL BB z u uW uL
  obtain ⟨Rows,RowsL,RowsR⟩ := regular_recycled_probe_rows A0 B0 E u D g q z α α' β gp qp zp ap ap' bp lo
    gap c cp cal EL uL' room
  have Den := regular_next_stage_historical_after_singleton anchor AA BB s w q g N z α α' β c sp wp gp qp Np gEq
    zp ap ap' bp am lo hi sw sn gap zL zr cp cal zB oldR oldFree
  obtain ⟨np,wp',rp,rEq,nL,wL,rR,oldF⟩ := Den
  have xRep : x=(fun j=> -(coordinates V (fun _=>Cc) j)) := by
    rw [anti]
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    dsimp only [V]
    grind only
  have oldEntry i j (ne : i≠j) :
      (NestedPairCoarseGauges s (fun t=>η t i) (fun t=>η t j) (fun t=>centroidRawProfile (Z t (active i)))
        (fun t=>centroidRawProfile (Z t (active j)))) ∨
      (NestedDirectedSharpGauges s (fun t=>η t i) (fun t=>η t j) (fun t=>K-dot (Z t (active i)) (Z t (active j)))) := by
    have pp t : 0<total t := by
      have V := AwgnFieldProjection.finSum_nonneg (α' t) (fun i=>le_of_lt (ap' t i))
      dsimp only [total,raw]
      rw [appended_reserved_owner_mass]
      have Q:=bp t
      grind only
    have NE : Fin.castAdd 1 i≠Fin.castAdd 1 j := by
      intro e
      have q := congrArg Fin.val e
      change i.val=j.val at q
      exact ne (Fin.ext q)
    have P := ent (Fin.castAdd 1 i) (Fin.castAdd 1 j) NE
    simp only [full,whole,append_reserved_owner_left] at P
    have nP t : 0<1/total t := inverse_positive_of_positive _ (pp t)
    have same t i : (1/total t)*raw t i=η t i := by dsimp [η];grind only
    rcases P with C|S
    · exact Or.inl (nested_pair_coarse_common_rescale s _ _ _ _ _ _ (fun t=>1/total t)
        nP (fun t=>by rw [same];have P:=hp t i;grind only)
        (fun t=>by rw [same];have P:=hp t j;grind only) C)
    · exact Or.inr (nested_directed_sharp_common_rescale s _ _ _ _ _ (fun t=>1/total t) 1 1 nP
        (by grind only) (by grind only)
        (fun t=>by rw [Lean.Grind.Semiring.one_mul,same];exact AwgnFieldToolkit.le_refl)
        (fun t=>by rw [Lean.Grind.Semiring.one_mul,same];exact AwgnFieldToolkit.le_refl) S)
  have zOld t : appendReservedOwner (AA t) (BB t)=(fun i=>Z t (active i)) := by
    funext i
    refine Fin.addCases (motive:=fun i=>appendReservedOwner (AA t) (BB t) i=Z t (active i)) ?_ ?_ i <;>
      intros <;> simp only [active,AA,BB,append_reserved_owner_left,append_reserved_owner_right]
  have zProj t : appendReservedOwner (A0 t) (B0 t)=(fun i=>orthogonalResidual (W t) (hw t) (Z t (active i))) := by
    funext i
    refine Fin.addCases (motive:=fun i=>appendReservedOwner (A0 t) (B0 t) i=orthogonalResidual (W t) (hw t) (Z t (active i))) ?_ ?_ i <;>
      intros <;> simp only [active,AA,BB,A0,B0,append_reserved_owner_left,append_reserved_owner_right]
  exact multistage_regular_full_activation_from_lower dim W W0 WI WL Head V HI EW' Z o good
    active (fun _ : Fin 1=>C) sg inj F f fg fd cover fl fW FF
    s (fun t=>q t/N t) κ rate (fun t=>N t*total t) K H Q S G fr K0 sp wp' rp κp np rEq sL κL wL nL fine
    η Rows hp hm RowsR x (fun _=>Cc) (fun _=> -(dot x v)) (fun _=>cp') xRep
    (fun i j=>by simpa only [zProj,←Hd] using RowsL i j) (fun _=>vL) (fun _=>zcL) xL (fun _=>xC) rR oldEntry
    (fun i=>by simpa only [zOld] using oldF i)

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
