import AWGNFullTailTwoGuardFullSupportSeven
import AWGNFirstSingleFullRankTwoGuardsClosedSeven
import AWGNTwoGuardProperFirstPacketSeven
import AWGNStableGroupWitnessFromHead
import AWGNSimplexFamilyCompactPolarGeometrySevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 8500000 in
theorem full_tail_two_guard_all_supports_seven {m n f q : Nat} (a : Fin (q+1)→Nat)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : (i : Fin (q+1))→Fin (a i+1)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (aa : ∀ i j,i≠j→∀ u v,A i u≠A j v) (fa : ∀ i j u,F i≠A j u)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (az : ∀ i j,ω (A i j)=0)
    (l : (i : Fin (q+1))→Fin (a i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (pick : Fin 5→Sigma (fun i : Fin (q+1)=>Fin (a i+1)))
    (EI : CoordinateIndependent (fun i=>v (A (pick i).1 (pick i).2)))
    (D : Fin 2→CentroidBlock m) (di : Function.Injective D) (dg : ∀ a,good (D a)) (dz : ∀ a,ω (D a)=0)
    (DI : CoordinateIndependent (fun a=>v (D a))) (dp : ∀ a,0<dot (v (D a)) (v (D a)))
    (off : ∀ a b,a≠b→dot (v (D a)) (v (D b))≤0)
    (da : ∀ a i j,D a≠A i j) (df : ∀ a i,D a≠F i)
    (DE : ∀ i j a,dot (v (A i j)) (v (D a))=0)
    (pk : ∀ i,SimplexCompactCovering W W0 Z o good (A i) s K S v id)
    (ai : ∀ i,Function.Injective (A i))
    (ta : ∀ i,CoordinateIndependent (fun j : Fin (a i)=>v (A i j.succ)))
    (ready : ∀ i,(pk i).weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o good
      (A i) s K H Q S G fr v (pk i)))
    (y : Fin f→Fin (n+7)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    Nonempty (StableGroupTargetWitness (q+1) good Z F) := by
  classical
  intro inv iw iv
  let U := fun t i=>coordinates (fun j=>Z t (A i j)) ((pk i).α t)
  have scan := full_tail_two_guard_full_support_reduction_seven a W W0 WL Z o good s K H Q S G K0 sp fr
    A ag F fg fi aa fa ω v az l lp lz pick EI D di dg dz DI dp off da df DE pk ai ta ready y yL iw iv
  rcases scan with ed|⟨i,τ,ts,θ,θp,θm,ed⟩|⟨b,b0,bE,bsep,act,path⟩
  · exact ⟨⟨id,(fun t=>Nat.lt_succ_self t),a,A,ag,aa,(fun i j k=>Ne.symm (fa k i j)),
      (fun t i=>(pk i).α t),(fun t i j=>le_of_lt ((pk i).ap t j)),(fun t i=>(pk i).am t),ed⟩⟩
  · let ix := omitFamilyIndex i
    have ixn j : ix j≠i := omitFamilyIndex_not i j
    have ixi : Function.Injective ix := omitFamilyIndex_inj i
    let J : Fin ((a i+1)+2)→CentroidBlock m := Fin.addCases (A i) D
    have jg j : good (J j) := Fin.addCases (motive:=fun j=>good (J j))
      (fun j=>by simpa only [J,Fin.addCases_left] using ag i j)
      (fun j=>by simpa only [J,Fin.addCases_right] using dg j) j
    have ja j k l : J j≠A (ix k) l := Fin.addCases (motive:=fun j=>J j≠A (ix k) l)
      (fun j=>by simpa only [J,Fin.addCases_left] using aa i (ix k) (Ne.symm (ixn k)) j l)
      (fun j=>by simpa only [J,Fin.addCases_right] using da j (ix k) l) j
    have jf j k : J j≠F k := Fin.addCases (motive:=fun j=>J j≠F k)
      (fun j=>by simpa only [J,Fin.addCases_left] using Ne.symm (fa k i j))
      (fun j=>by simpa only [J,Fin.addCases_right] using df j k) j
    exact stable_group_witness_from_head (fun j=>a (ix j)) good Z F J (fun j=>A (ix j))
      jg (fun j=>ag (ix j)) ja (fun j k ne=>aa (ix j) (ix k) (fun e=>ne (ixi e))) jf (fun i j k=>Ne.symm (fa k (ix i) j))
      τ ts θ (fun t i=>(pk (ix i)).α (τ t)) θp θm (fun t i j=>le_of_lt ((pk (ix i)).ap _ _)) (fun t i=>(pk (ix i)).am _) ed
  · let x : Fin (q+1+f)→Fin (n+7)→R := Fin.addCases (fun i=>(pk i).val) y
    let g : Fin (q+1+f)→R := Fin.addCases (fun i=>(pk i).weight) (fun _ : Fin f=>(1:R))
    obtain ⟨r,u,w,uw,rz,bp,rep,orth,rest⟩ :=
      two_guard_proper_first_packet_seven (fun i=>v (D i)) x g b b0 bE bsep act path
    obtain ⟨i,ri⟩ : ∃ i,r=Fin.castAdd f i := by
      revert rz
      refine Fin.addCases (motive:=fun i=>g i=0→∃ j,i=Fin.castAdd f j) (fun i _=>⟨i,rfl⟩) ?_ r
      intro i h
      have H : (1:R)=0 := by simpa only [g,Fin.addCases_right] using h
      grind only
    subst r
    let ix := omitFamilyIndex i
    have ixn j : ix j≠i := omitFamilyIndex_not i j
    have ixi : Function.Injective ix := omitFamilyIndex_inj i
    have no j : Fin.castAdd f (ix j)≠Fin.castAdd f i := fun e=>ixn j (Fin.ext (congrArg (fun a : Fin (q+1+f)=>a.val) e))
    have faNe j : Fin.natAdd (q+1) j≠Fin.castAdd f i := by
      intro e
      have E := congrArg Fin.val e
      change q+1+j.val=i.val at E
      have h:=i.isLt
      omega
    let E := fun j=>v (A (pick j).1 (pick j).2)
    let H₀ := joinVectors W0 E
    let Hd := joinVectors H₀ (fun _ : Fin 1=>v (D u))
    have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
    have norm D (dg : good D) i : dot (W0 i) (v D)=0 := geom.2.1 _ dg _ _
      (fun t=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (iv D dg) i
    have h0 : CoordinateIndependent H₀ := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 EI
      (fun j k=>norm _ (ag _ _) j)
    have DO j k : dot (H₀ j) (v (D k))=0 := Fin.addCases (motive:=fun j=>dot (H₀ j) (v (D k))=0)
      (fun j=>by simpa only [H₀,joinVectors,Fin.addCases_left] using norm _ (dg k) j)
      (fun j=>by simpa only [E,H₀,joinVectors,Fin.addCases_right] using DE (pick j).1 (pick j).2 k) j
    have HI : CoordinateIndependent Hd := AwgnFieldProjection.independent_orthogonal_join _ _ h0
      (one_row_independent_of_positive _ (dp u)) (fun i _=>DO i u)
    have HW j : dot (Hd j) (v (D w))=0 := Fin.addCases (motive:=fun j=>dot (Hd j) (v (D w))=0)
      (fun j=>by simpa only [Hd,joinVectors,Fin.addCases_left] using DO j w)
      (fun _=>by simpa only [Hd,joinVectors,Fin.addCases_right] using orth) j
    have cover (z : Fin (n+7)→R) (zW : ∀ i,dot (W0 i) z=0) (zE : ∀ i,dot (E i) z=0) (zG : dot (v (D u)) z=0) :
        ∀ j,dot (Hd j) z=0 :=
      Fin.addCases (motive:=fun j=>dot (Hd j) z=0)
        (fun j=>Fin.addCases (motive:=fun j=>dot (Hd (Fin.castAdd 1 j)) z=0)
          (fun j=>by simpa only [Hd,H₀,joinVectors,Fin.addCases_left] using zW j)
          (fun j=>by simpa only [Hd,H₀,joinVectors,Fin.addCases_left,Fin.addCases_right] using zE j) j)
        (fun _=>by simpa only [Hd,joinVectors,Fin.addCases_right] using zG)
    have facts k := simplex_family_compact_polar_geometry_seven (fun i=>a i+1) W W0 WL Z o good A ag aa F fg fi fa
      s K H Q S G fr ω v az l lp lz pick (D k) (dg k) (dz k) (da k) (df k) id (fun t=>Nat.lt_succ_self t) pk y yL iw iv
    obtain ⟨LW,LE,_,_,_⟩ := facts u
    have xH h j : dot (Hd h) (pk (ix j)).val=0 := cover (pk (ix j)).val
      (fun i=>by simpa only [Fin.addCases_left] using LW i (Fin.castAdd f (ix j)))
      (fun i=>by simpa only [Fin.addCases_left,E] using LE i (Fin.castAdd f (ix j))) (by simpa only [x,Fin.addCases_left] using rest _ (no j)) h
    have yH h j : dot (Hd h) (y j)=0 := cover (y j)
      (fun i=>by simpa only [Fin.addCases_right] using LW i (Fin.natAdd (q+1) j))
      (fun i=>by simpa only [Fin.addCases_right,E] using LE i (Fin.natAdd (q+1) j)) (by simpa only [x,Fin.addCases_right] using rest _ (faNe j)) h
    have xD j : dot (v (D w)) (pk (ix j)).val≤0 := by
      simpa only [Fin.addCases_left] using (facts w).2.2.1 (Fin.castAdd f (ix j))
    have yD j : dot (v (D w)) (y j)≤0 := by
      simpa only [Fin.addCases_right] using (facts w).2.2.1 (Fin.natAdd (q+1) j)
    have normal (x : Fin (n+7)→R) (xW : ∀ i,dot (W0 i) x=0)
        (xA : ∀ j : Fin (a i),dot (v (A i j.succ)) x=0) (xG : dot (v (D u)) x=0)
        (xB : ∀ j k,dot (v (A (ix j) k)) x=0) : ∀ j,dot (Hd j) x=0 := by
      apply cover x xW _ xG
      intro j
      change dot (v (A (pick j).1 (pick j).2)) x=0
      rcases omitFamilyIndex_covers i (pick j).1 with h|⟨k,h⟩
      · generalize (pick j).2=z
        revert z
        rw [h]
        intro z
        refine Fin.cases ?_ xA z
        have L := congrArg (dot x) (lz i)
        rw [AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.dot_zero_right,AwgnFieldProjection.finSum_succ] at L
        have eq : (fun j : Fin (a i)=>l i j.succ*dot x (v (A i j.succ)))=(fun _=>0) := by
          funext j;rw [dot_comm x,xA,AwgnFieldToolkit.mul_zero]
        rw [eq,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] at L
        have I := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show l i 0≠0 by have p:=lp i 0;grind only)
        have U := congrArg (fun z:R=>z*(1/l i 0)) L
        rw [dot_comm]
        grind only
      · generalize (pick j).2=z
        revert z
        rw [h]
        exact xB k
    have rz' : (pk i).weight=0 := by simpa only [g,Fin.addCases_left] using rz
    have rep' : (pk i).val=(fun j=> -(b (Fin.castAdd f i) u*v (D u) j)) := by simpa only [x,Fin.addCases_left] using rep
    obtain ⟨rA⟩ := ready i rz'
    exact first_single_full_rank_two_guards_closed_seven (fun j=>a (ix j)) W W0 WL Z o good s K H Q S G K0 sp fr
      (A i) (ag i) (ai i) (fun j=>A (ix j)) (fun j=>ag (ix j)) (fun j=>ai (ix j))
      (fun j=>aa _ _ (ixn j)) (fun j k ne=>aa _ _ (fun e=>ne (ixi e))) (D u) (dg u)
      (da u i) (fun j=>da u (ix j)) v ω (dz u) (fun j=>az (ix j)) (az i) (l i) (lp i) (lz i)
      (dp u) (ta i) (fun j=>DE i j.succ u) (pk i) rz' rA (b (Fin.castAdd f i) u) bp rep'
      (fun j=>pk (ix j)) (fun j=>l (ix j)) (fun j=>lp (ix j)) (fun j=>lz (ix j))
      F fg fi (fun j=>fa j i) (fun j k=>fa j (ix k)) (fun j=>Ne.symm (df u j)) y yL
      Hd HI (D w) (dg w) (dz w) (da w i) (fun e=>uw (di e).symm) (fun j=>da w (ix j)) (df w)
      (fun j=>DE i j.succ w) orth (fun j=>ta (ix j)) (fun j i=>DE (ix j) i.succ w)
      (fun j=>ready (ix j)) (dp w) HW xH yH xD yD normal iw iv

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
