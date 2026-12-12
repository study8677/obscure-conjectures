import AWGNTwoHeadsAndFamilyLastActivationsSeven
import AWGNSelectedLastActivationStableFamilyFinishSeven
import AWGNDisjointHeadsLastGuardDichotomyMultiSeven
import AWGNAlignedSecondSingletonActivationSeven
import AWGNDisjointHeadRayFromPhysicalFamily
import AWGNOmitFamilyIndex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem four_simplexes_second_singleton_disjoint_actual_seven {m n a f : Nat} (b : Fin 3→Nat)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (B : (i : Fin 3)→Fin (b i+1)→CentroidBlock m) (bg : ∀ i j,good (B i j))
    (bi : ∀ i,Function.Injective (B i))
    (ba : ∀ i j l,B i j≠A l) (bb : ∀ i j,i≠j→∀ u w,B i u≠B j w)
    (Gd : CentroidBlock m) (gg : good Gd) (ga : ∀ i,Gd≠A i) (gb : ∀ i j,Gd≠B i j)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R)
    (gz : ω Gd=0) (bz : ∀ i j,ω (B i j)=0)
    (az : ∀ j,ω (A j)=0)
    (lA : Fin (a+1)→R) (lAp : ∀ j,0<lA j) (lAz : coordinates (fun j=>v (A j)) lA=(fun _=>0))
    (Gpos : 0<dot (v Gd) (v Gd))
    (ti : CoordinateIndependent (fun j : Fin a=>v (A j.succ)))
    (tg : ∀ j : Fin a,dot (v (A j.succ)) (v Gd)=0)
    (p : SimplexCompactCovering W W0 Z o good A s K S v id)
    (pz : p.weight=0)
    (c_initial : R) (cp : 0<c_initial) (cx : p.val=(fun j=> -(c_initial*v Gd j)))
    (pb : ∀ i,SimplexCompactCovering W W0 Z o good (B i) s K S v id)
    (l : (i : Fin 3)→Fin (b i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (B i j)) (l i)=(fun _=>0))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j k,F i≠B j k) (fd : ∀ i,F i≠Gd)
    (y : Fin f→Fin (n+7)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (Hd : Fin (n+5)→Fin (n+7)→R) (HdI : CoordinateIndependent Hd)
    (D : Fin 2→CentroidBlock m) (dg : ∀ j,good (D j)) (dz : ∀ j,ω (D j)=0)
    (da : ∀ j i,D j≠A i) (dd : ∀ j,D j≠Gd) (db : ∀ r i j,D r≠B i j) (df : ∀ r i,D r≠F i)
    (bti : ∀ i,CoordinateIndependent (fun j : Fin (b i)=>v (B i j.succ)))
    (be : ∀ i (j : Fin (b i)) r,dot (v (B i j.succ)) (v (D r))=0)
    (beAll : ∀ i j r,dot (v (B i j)) (v (D r))=0)
    (bready : ∀ i,(pb i).weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o good (B i)
      s K H Q S G fr v (pb i)))
    (tDAll : ∀ i j,dot (v (A i)) (v (D j))=0)
    (tD : ∀ (i : Fin a) j,dot (v (A i.succ)) (v (D j))=0)
    (gD : ∀ j,dot (v Gd) (v (D j))=0)
    (DI : CoordinateIndependent (fun j=>v (D j))) (di : Function.Injective D) (HDo : ∀ i j,dot (Hd i) (v (D j))=0)
    (off : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0)
    (xbH : ∀ i j,dot (Hd i) (pb j).val=0) (yH : ∀ i j,dot (Hd i) (y j)=0)
    (xbD : ∀ i j,dot (v (D i)) (pb j).val≤0) (yD : ∀ i j,dot (v (D i)) (y j)≤0)
    (sel : Fin 3) (u : Fin 2) (w : Fin 2) (uw : u≠w) (sepDW : dot (v (D u)) (v (D w))=0)
    (xbU : ∀ j,j≠sel→dot (v (D u)) (pb j).val=0) (yU : ∀ j,dot (v (D u)) (y j)=0)
    (normD : ∀ j,0<dot (v (D j)) (v (D j)))
    (normal : ∀ x : Fin (n+7)→R,(∀ i,dot (W0 i) x=0)→(∀ j : Fin a,dot (v (A j.succ)) x=0)→
      dot (v Gd) x=0→(∀ i j,dot (v (B i j)) x=0)→∀ i,dot (Hd i) x=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let C := appendReservedOwner A Gd
    let ref := joinVectors (fun i : Fin a=>v (A i.succ)) (fun _ : Fin 1=>v Gd)
    ∀ (_act : ActivatedSimplexGuards W Z o good s K H Q S G fr C ref) (σ : Nat→Nat),StrictSteps σ →
    (pb sel).weight=0 → ∀ c : R,0<c → (pb sel).val=(fun j=> -(c*v (D u) j)) →
    Nonempty (StableGroupTargetWitness 4 good Z F) := by
  classical
  intro inv iw iv C ref act σ ss zz c cp2 xx
  let B' := appendReservedOwner (B sel) (D u)
  let refB := joinVectors (fun j : Fin (b sel)=>v (B sel j.succ)) (fun _ : Fin 1=>v (D u))
  let k := omitFamilyIndex sel
  have ki : Function.Injective k := omitFamilyIndex_inj sel
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have norm E (eg : good E) i : dot (W0 i) (v E)=0 := geom.2.1 _ eg _ _ (fun t=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (iv E eg) i
  have ri : CoordinateIndependent ref :=
    AwgnFieldProjection.independent_orthogonal_join _ _ ti (one_row_independent_of_positive _ Gpos) (fun j _=>tg j)
  have rw i j : dot (W0 i) (ref j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (ref j)=0)
    (fun j=>by simpa only [ref,joinVectors,Fin.addCases_left] using norm _ (ag j.succ) i)
    (fun j=>by simpa only [ref,joinVectors,Fin.addCases_right] using norm _ gg i) j
  have cg i : good (C i) := Fin.addCases (motive:=fun i=>good (C i))
    (fun j=>by simpa only [C,append_reserved_owner_left] using ag j)
    (fun _=>by simpa only [C,append_reserved_owner_right] using gg) i
  have ci : Function.Injective C := append_reserved_owner_injective _ _ ai (fun j=>Ne.symm (ga j))
  have disC Y (a : ∀ i,Y≠A i) (g : Y≠Gd) i : Y≠C i := Fin.addCases (motive:=fun i=>Y≠C i)
    (fun i=>by simpa only [C,append_reserved_owner_left] using a i)
    (fun _=>by simpa only [C,append_reserved_owner_right] using g) i
  have kj t : k t≠sel := omitFamilyIndex_not sel t
  have nonpos (X Y : CentroidBlock m) (gx : good X) (gy : good Y) (ne : X≠Y)
      (zx : ω X=0) (zy : ω Y=0) : dot (v X) (v Y)≤0 := by
    exact normalized_relative_pair_score_nonpositive _
      (fun t=>Z t X) (fun t=>Z t Y) (fun t=>inv t X) (fun t=>inv t Y) K 0 0 (v X) (v Y)
      (relative_identity_score (fun t=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ gx gy ne))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (zx ▸ iw X gx) (zy ▸ iw Y gy) (by rw [AwgnFieldToolkit.zero_mul]) (iv X gx) (iv Y gy)
  have ee (i : Fin a) j : dot (v (A i.succ)) (v (B sel j))=0 := by
    rw [dot_comm]
    apply positive_dependency_polar_is_orthogonal (fun z=>v (B sel z)) (l sel) (lp sel) (lz sel)
      (v (A i.succ)) _ j
    intro z
    rw [dot_comm]
    exact nonpos _ _ (ag i.succ) (bg sel z) (Ne.symm (ba sel z i.succ)) (az i.succ) (bz sel z)
  have ggB j : dot (v Gd) (v (B sel j))=0 := by
    rw [dot_comm]
    apply positive_dependency_polar_is_orthogonal (fun z=>v (B sel z)) (l sel) (lp sel) (lz sel) (v Gd) _ j
    intro z
    rw [dot_comm]
    exact nonpos _ _ gg (bg sel z) (gb sel z) gz (bz sel z)
  have rb i (j : Fin (b sel)) : dot (ref i) (v (B sel j.succ))=0 :=
    Fin.addCases (motive:=fun i=>dot (ref i) (v (B sel j.succ))=0)
      (fun i=>by simpa only [ref,joinVectors,Fin.addCases_left] using ee i j.succ)
      (fun _=>by simpa only [ref,joinVectors,Fin.addCases_right] using ggB j.succ) i
  have rd i j : dot (ref i) (v (D j))=0 :=
    Fin.addCases (motive:=fun i=>dot (ref i) (v (D j))=0)
      (fun i=>by simpa only [ref,joinVectors,Fin.addCases_left] using tD i j)
      (fun _=>by simpa only [ref,joinVectors,Fin.addCases_right] using gD j) i
  obtain ⟨rates⟩ := bready sel zz
  obtain ⟨ρ,rs,L,R0,le,re,lab,_⟩ := aligned_second_singleton_activation_seven W W0 WL Z o good s K H Q S G K0 sp fr
    C ref act σ ss (B sel) (bg sel) (bi sel) (D u) (dg u) (db u sel) v ω (dz u) (normD u)
    (bti sel) (fun i=>be sel i u) (pb sel) zz rates c cp2 xx
    (fun i j=>Ne.symm (disC _ (ba sel j) (Ne.symm (gb sel j)) i)) (fun i=>Ne.symm (disC _ (da u) (dd u) i))
    rb (fun i=>rd i u) iw iv
  have time t : R0.σ t=L.σ t := (re t).trans (le t).symm
  let R' := R0.withExactScheduleSix L.σ time
  let HH := joinVectors Hd (fun _ : Fin 1=>v (D u))
  have hi : CoordinateIndependent HH := AwgnFieldProjection.independent_orthogonal_join _ _ HdI
    (one_row_independent_of_positive _ (normD u)) (fun i _=>HDo i u)
  have kill (x : Fin (n+7)→R) (h : ∀ i,dot (Hd i) x=0) (d : dot (v (D u)) x=0) (i : Fin (n+6)) :
      dot (HH i) x=0 := Fin.addCases (motive:=fun i=>dot (HH i) x=0)
    (fun i=>by simpa only [HH,joinVectors,Fin.addCases_left] using h i)
    (fun _=>by simpa only [HH,joinVectors,Fin.addCases_right] using d) i
  have span (x : Fin (n+7)→R) (ww : ∀ i,dot (W0 i) x=0)
      (xx : ∀ i : Fin a,dot (v (A i.succ)) x=0)
      (xb : ∀ i j : _,dot (v (B i (Fin.succ (j : Fin (b i))))) x=0)
      (xG : dot (v Gd) x=0) (xu : dot (v (D u)) x=0) (xv : dot (v (D w)) x=0) : x=(fun _=>0) := by
    have ob i j : dot (v (B i j)) x=0 := by
      refine Fin.cases ?_ (xb i) j
      have H := congrArg (dot x) (lz i)
      rw [AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.dot_zero_right,AwgnFieldProjection.finSum_succ] at H
      have S : (fun j : Fin (b i)=>l i j.succ*dot x (v (B i j.succ)))=(fun _=>0) := by
        funext j;rw [dot_comm x,xb,AwgnFieldToolkit.mul_zero]
      rw [S,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] at H
      have q := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show l i 0≠0 by have h:=lp i 0;grind only)
      have r := congrArg (fun v:R=>v*(1/l i 0)) H
      rw [dot_comm];grind only
    apply full_normal_guard_orthogonal_zero Hd HdI _ DI HDo off x (normal x ww xx xG ob)
    intro j
    rcases two_polar_label_covers u j with eq|eq
    · subst j;exact xu
    · have e : other_polar_label u=w := by
        rcases two_polar_label_covers u w with h|h
        · exact (uw h.symm).elim
        · exact h.symm
      rw [eq,e];exact xv
  have sepx (Y : CentroidBlock m) (yb : ∀ j,Y≠B sel j) (yd : Y≠D u) j : Y≠B' j :=
    Fin.addCases (motive:=fun j=>Y≠B' j)
      (fun j=>by simpa only [B',append_reserved_owner_left] using yb j)
      (fun _=>by simpa only [B',append_reserved_owner_right] using yd) j
  have bg' j : good (B' j) := Fin.addCases (motive:=fun j=>good (B' j))
    (fun j=>by simpa only [B',append_reserved_owner_left] using bg sel j)
    (fun _=>by simpa only [B',append_reserved_owner_right] using dg u) j
  have bi' : Function.Injective B' := append_reserved_owner_injective _ _ (bi sel) (fun j=>Ne.symm (db u sel j))
  let kAr := fun t=>b (k t)
  let stableC : (t : Fin 2)→Fin (kAr t+1)→CentroidBlock m := fun t=>B (k t)
  have lc t j := disC _ (ba (k t) j) (Ne.symm (gb (k t) j))
  have rc t j := sepx _ (bb (k t) sel (kj t) j) (Ne.symm (db u (k t) j))
  have stableSep t w (ne : t≠w) := bb (k t) (k w) (fun eq=>ne (ki eq))
  have fill (x : Fin (n+7)→R)
      (xs : ∀ j : Fin (b sel),dot (v (B sel j.succ)) x=0)
      (xr : ∀ t (j : Fin (b (k t))),dot (v (B (k t) j.succ)) x=0) :
      ∀ t (j : Fin (b t)),dot (v (B t j.succ)) x=0 := by
    intro t
    rcases omitFamilyIndex_covers sel t with rfl|⟨u,hu⟩
    · exact xs
    · rw [hu];exact xr u
  apply disjoint_heads_last_guard_dichotomy_multi_seven (c:=2) W W0 WL Z o good s K H Q S G sp fr
    C cg ci B' bg' bi' lab kAr stableC (fun t=>bg (k t)) lc rc stableSep v ω (fun t=>pb (k t)) ref refB L R0 time F fg fi
    (fun i=>disC _ (fa i) (fd i)) (fun i=>sepx _ (fb i sel) (Ne.symm (df u i))) (fun i t=>fb i (k t)) y yL
    HH hi (D w) (normD w) (kill _ (fun i=>HDo i w) sepDW) (fun t=>kill _ (fun i=>xbH i (k t)) (xbU (k t) (kj t)))
    (fun i j=>kill _ (fun i=>yH i j) (yU j) i) (fun t=>xbD w (k t)) (yD w) iw iv _ _ ?_
  · intro δ ds P
    let τ := fun t=>L.σ (δ t)
    let old := HistoricalGuardSponsor.ofCover (pb sel) (bg sel) sp (v (D u)) c cp2 zz xx
    exact P.lastRayFromPhysicalFamily A b B C Gd (D u) (D w) L sp
      bg bz (fun t j=>disC _ (ba t j) (Ne.symm (gb t j))) l lp lz
      (dg u) (dz u) (disC _ (da u) (dd u)) (dg w) (dz w) (disC _ (da w) (dd w))
      (old.along τ (strict_steps_compose_sequences L.σ δ L.ss ds))
      (fun i=>disC _ (ba sel i) (Ne.symm (gb sel i))) (normD w) (fun i=>norm _ (dg w) i)
      (fun i=>tD i w) (gD w) (fun t i=>beAll t i w) sepDW span
  · intro δ ds P
    let τ := fun t=>L.σ (δ t)
    let old := HistoricalGuardSponsor.ofCover p ag sp (v Gd) c_initial cp pz cx
    let r : Fin 3→Nat := Fin.cases a kAr
    let T : (i : Fin 3)→Fin (r i+1)→CentroidBlock m :=
      Fin.cases (motive:=fun i=>Fin (r i+1)→CentroidBlock m) A stableC
    let z : (i : Fin 3)→Fin (r i+1)→R :=
      Fin.cases (motive:=fun i=>Fin (r i+1)→R) lA (fun t=>l (k t))
    exact P.lastRayFromPhysicalFamily (B sel) r T B' (D u) Gd (D w) R' sp
      (fun t=>Fin.cases (motive:=fun i=>∀ j,good (T i j)) ag (fun t=>bg (k t)) t)
      (fun t=>Fin.cases (motive:=fun i=>∀ j,ω (T i j)=0) az (fun t=>bz (k t)) t)
      (fun t=>Fin.cases (motive:=fun i=>∀ j k,T i j≠B' k)
        (fun j=>sepx _ (fun i=>Ne.symm (ba sel i j)) (Ne.symm (da u j))) rc t)
      z (fun t=>Fin.cases (motive:=fun i=>∀ j,0<z i j) lAp (fun t=>lp (k t)) t)
      (fun t=>Fin.cases (motive:=fun i=>coordinates (fun j=>v (T i j)) (z i)=(fun _=>0)) lAz (fun t=>lz (k t)) t)
      gg gz (sepx _ (gb sel) (Ne.symm (dd u))) (dg w) (dz w)
      (sepx _ (db w sel) (fun eq=>uw (di eq).symm))
      (old.along τ (strict_steps_compose_sequences L.σ δ L.ss ds))
      (fun i=>sepx _ (fun j=>Ne.symm (ba sel j i)) (Ne.symm (da u i))) (normD w) (fun i=>norm _ (dg w) i)
      (fun i=>be sel i w) sepDW
      (fun t=>Fin.cases (motive:=fun i=>∀ j,dot (v (T i j)) (v (D w))=0) (fun j=>tDAll j w) (fun t j=>beAll (k t) j w) t)
      (gD w) (fun x ww selT y gU gI gW=>span x ww (y 0) (fill x selT (fun t=>y t.succ)) gI gU gW)
  · intro δ ds PA PB χ ar atoms α prep M res x Ω i β βp wz rz st fz
    have cs : StrictSteps χ := strict_steps_compose_sequences L.σ δ L.ss ds
    let Lχ := fun (X : Nat→R) (z : R) (h : RealConverges X z)=>limit_along_strict_steps X z h χ cs
    let frχ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G χ cs fr
    have refBi : CoordinateIndependent refB := AwgnFieldProjection.independent_orthogonal_join _ _ (bti sel)
      (one_row_independent_of_positive _ (normD u)) (fun j _=>be sel j u)
    have refBw i j : dot (W0 i) (refB j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (refB j)=0)
      (fun j=>by simpa only [refB,joinVectors,Fin.addCases_left] using norm _ (bg sel j.succ) i)
      (fun _=>by simpa only [refB,joinVectors,Fin.addCases_right] using norm _ (dg u) i) j
    have refBd j : dot (refB j) (v (D w))=0 := Fin.addCases (motive:=fun j=>dot (refB j) (v (D w))=0)
      (fun j=>by simpa only [refB,joinVectors,Fin.addCases_left] using be sel j w)
      (fun _=>by simpa only [refB,joinVectors,Fin.addCases_right] using sepDW) j
    have dcw := disC (D w) (da w) (dd w)
    have dbw := sepx (D w) (db w sel) (fun eq=>uw (di eq).symm)
    let gN : Fin 4→Nat := fun i=>Fin.cases (motive:=fun _=>Nat) (a+1)
      (fun j=>Fin.cases (motive:=fun _=>Nat) (b sel+1) kAr j) i
    let pr : (j : Fin 4)→Fin (gN j)→Fin (n+7)→R :=
      Fin.cases (motive:=fun j=>Fin (gN j)→Fin (n+7)→R) ref
        (Fin.cases (motive:=fun j=>Fin (gN j.succ)→Fin (n+7)→R) refB (fun t j=>v (B (k t) j.succ)))
    let cols j := joinVectors (pr j) (fun _ : Fin 1=>v (D w))
    obtain ⟨stage⟩ : Nonempty (ActivatedSimplexGuards (fun t=>W (χ t)) (fun t=>Z (χ t)) o good
      (fun t=>s (χ t)) K H Q S G frχ (appendReservedOwner (atoms i) (D w)) (cols i)) :=
      all_two_heads_and_family_last_activations_seven kAr W W0 WL Z o good s K H Q S G K0 sp fr
        C cg ci B' bg' bi' stableC (fun t=>bg (k t)) (fun t=>bi (k t)) v ω (fun t=>pb (k t)) (fun t=>bready (k t)) ref refB ri refBi rw refBw
        L R0 time δ ds (D w) (dg w) (dz w) dcw dbw (fun t=>db w (k t)) (normD w) (fun j=>rd j w)
        refBd (fun t j=>be (k t) j w) (fun t=>bti (k t)) PA PB iw iv i β βp wz rz
    let r : Fin 4→Nat := Fin.cases (a+1) (Fin.cases (b sel+1) (fun t=>b (k t)+1))
    let core : (i : Fin 4)→Fin (r i)→CentroidBlock m :=
      Fin.cases (motive:=fun i=>Fin (r i)→CentroidBlock m) A
        (Fin.cases (motive:=fun i=>Fin (r i.succ)→CentroidBlock m) (B sel) (fun t=>B (k t)))
    let coa : (i : Fin 4)→Fin (r i)→R :=
      Fin.cases (motive:=fun i=>Fin (r i)→R) lA
        (Fin.cases (motive:=fun i=>Fin (r i.succ)→R) (l sel) (fun t=>l (k t)))
    have ac i : ∀ j,good (atoms i j) := Fin.cases (motive:=fun i=>∀ j,good (atoms i j)) cg
      (Fin.cases (motive:=fun j=>∀ u,good (atoms j.succ u)) bg' (fun t=>bg (k t))) i
    have aInj i : Function.Injective (atoms i) := Fin.cases (motive:=fun i=>Function.Injective (atoms i)) ci
      (Fin.cases (motive:=fun j=>Function.Injective (atoms j.succ)) bi' (fun t=>bi (k t))) i
    have ca i : ∀ j,good (core i j) := Fin.cases (motive:=fun i=>∀ j,good (core i j)) ag
      (Fin.cases (motive:=fun j=>∀ u,good (core j.succ u)) (bg sel) (fun t=>bg (k t))) i
    have cz i : ∀ j,ω (core i j)=0 := Fin.cases (motive:=fun i=>∀ j,ω (core i j)=0) az
      (Fin.cases (motive:=fun j=>∀ u,ω (core j.succ u)=0) (bz sel) (fun t=>bz (k t))) i
    have cc i : ∀ j,0<coa i j := Fin.cases (motive:=fun i=>∀ j,0<coa i j) lAp
      (Fin.cases (motive:=fun j=>∀ u,0<coa j.succ u) (lp sel) (fun t=>lp (k t))) i
    have cZ i : coordinates (fun j=>v (core i j)) (coa i)=(fun _=>0) :=
      Fin.cases (motive:=fun i=>coordinates (fun j=>v (core i j)) (coa i)=(fun _=>0)) lAz
        (Fin.cases (motive:=fun j=>coordinates (fun u=>v (core j.succ u)) (coa j.succ)=(fun _=>0))
          (lz sel) (fun t=>lz (k t))) i
    have ap t i : ∀ j,0≤α t i j := Fin.cases (motive:=fun i=>∀ j,0≤α t i j)
      (fun j=>le_of_lt (L.tp _ _)) (Fin.cases (motive:=fun i=>∀ j,0≤α t i.succ j)
        (fun j=>le_of_lt (R'.tp _ _)) (fun t j=>le_of_lt ((pb (k t)).ap _ _))) i
    have am t i : finSum (α t i)=1 := Fin.cases (motive:=fun i=>finSum (α t i)=1)
      (L.tm _) (Fin.cases (motive:=fun i=>finSum (α t i.succ)=1) (R'.tm _) (fun t=>(pb (k t)).am _)) i
    have fA j i : ∀ h,F j≠atoms i h := Fin.cases (motive:=fun i=>∀ h,F j≠atoms i h)
      (disC _ (fa j) (fd j)) (Fin.cases (motive:=fun i=>∀ h,F j≠atoms i.succ h)
        (sepx _ (fb j sel) (Ne.symm (df u j))) (fun t=>fb j (k t))) i
    have dA i : ∀ j,D w≠atoms i j := Fin.cases (motive:=fun i=>∀ j,D w≠atoms i j) dcw
      (Fin.cases (motive:=fun i=>∀ j,D w≠atoms i.succ j) dbw (fun t=>db w (k t))) i
    have sep : ∀ i j,i≠j→∀ a b,atoms i a≠atoms j b := by
      intro i j
      refine Fin.cases (motive:=fun i=>i≠j→∀ a b,atoms i a≠atoms j b) ?_ ?_ i
      · exact Fin.cases (motive:=fun j=>0≠j→∀ a b,atoms 0 a≠atoms j b) (fun h=>(h rfl).elim)
          (Fin.cases (motive:=fun j=>0≠j.succ→∀ a b,atoms 0 a≠atoms j.succ b)
            (fun _=>lab) (fun t _ a b=>Ne.symm (lc t b a))) j
      · intro i
        refine Fin.cases (motive:=fun j=>i.succ≠j→∀ a b,atoms i.succ a≠atoms j b) ?_ ?_ j
        · exact Fin.cases (motive:=fun i=>i.succ≠0→∀ a b,atoms i.succ a≠atoms 0 b)
            (fun _ a b=>Ne.symm (lab b a)) (fun t _ a b=>lc t a b) i
        · intro j ne
          revert ne
          refine Fin.cases (motive:=fun i=>i.succ≠j.succ→∀ a b,atoms i.succ a≠atoms j.succ b) ?_ ?_ i
          · exact Fin.cases (motive:=fun j=>(0:Fin 3).succ≠j.succ→∀ a b,atoms ((0:Fin 3).succ) a≠atoms j.succ b)
              (fun h=>(h rfl).elim) (fun t _ a b=>Ne.symm (rc t b a)) j
          · intro i
            exact Fin.cases (motive:=fun j=>i.succ.succ≠j.succ→∀ a b,atoms i.succ.succ a≠atoms j.succ b)
              (fun _ a b=>rc i a b) (fun t ne=>stableSep i t (fun eq=>ne (congrArg (fun x : Fin 2=>x.succ.succ) eq))) j
    have incl i : ∀ j,∃ u,core i j=atoms i u := Fin.cases (motive:=fun i=>∀ j,∃ u,core i j=atoms i u)
      (fun j=>⟨Fin.castAdd 1 j,(append_reserved_owner_left _ _ _).symm⟩)
      (Fin.cases (motive:=fun j=>∀ h,∃ u,core j.succ h=atoms j.succ u)
        (fun j=>⟨Fin.castAdd 1 j,(append_reserved_owner_left _ _ _).symm⟩) (fun _ j=>⟨j,rfl⟩)) i
    let gd0 : Fin 2→CentroidBlock m := Fin.cases Gd (fun _=>D u)
    let owner : Fin 2→Fin 4 := Fin.cases 0 (fun _=>1)
    let oldA := (HistoricalGuardSponsor.ofCover p ag sp (v Gd) c_initial cp pz cx).along χ cs
    let oldB := (HistoricalGuardSponsor.ofCover (pb sel) (bg sel) sp (v (D u)) c cp2 zz xx).along χ cs
    let hist : ∀ j,HistoricalGuardSponsor (fun t=>W (χ t)) (fun t=>Z (χ t)) o good (fun t=>s (χ t)) K S (v (gd0 j)) :=
      Fin.cases (motive:=fun j=>HistoricalGuardSponsor (fun t=>W (χ t)) (fun t=>Z (χ t)) o good
        (fun t=>s (χ t)) K S (v (gd0 j))) oldA (fun _=>oldB)
    have hg j : good (gd0 j) := Fin.cases (motive:=fun j=>good (gd0 j)) gg (fun _=>dg u) j
    have hz j : ω (gd0 j)=0 := Fin.cases (motive:=fun j=>ω (gd0 j)=0) gz (fun _=>dz u) j
    have hd j : gd0 j≠D w := Fin.cases (motive:=fun j=>gd0 j≠D w) (Ne.symm (dd w)) (fun _ e=>uw (di e)) j
    have hs j : ∀ z,∃ u,(hist j).atoms z=atoms (owner j) u :=
      Fin.cases (motive:=fun j=>∀ z,∃ u,(hist j).atoms z=atoms (owner j) u)
        (fun z=>incl 0 z) (fun _ z=>incl 1 z) j
    have hdinc j : ∃ u,gd0 j=atoms (owner j) u := Fin.cases (motive:=fun j=>∃ u,gd0 j=atoms (owner j) u)
      ⟨Fin.natAdd (a+1) 0,(append_reserved_owner_right _ _ _).symm⟩
      (fun _=>⟨Fin.natAdd (b sel+1) 0,(append_reserved_owner_right _ _ _).symm⟩) j
    let count : Fin 4→Nat := Fin.cases 1 (Fin.cases 1 (fun _ : Fin 2=>2))
    let pick : (i : Fin 4)→Fin (count i)→Fin 2 :=
      Fin.cases (motive:=fun i=>Fin (count i)→Fin 2) (fun _=>1)
        (Fin.cases (motive:=fun i=>Fin (count i.succ)→Fin 2) (fun _=>0) (fun _=>id))
    have dne i : ∀ j,owner (pick i j)≠i := Fin.cases (motive:=fun i=>∀ j,owner (pick i j)≠i)
      (fun _ h=>by have h' := congrArg Fin.val h;change (1:Nat)=0 at h';omega)
      (Fin.cases (motive:=fun i=>∀ j,owner (pick i.succ j)≠i.succ)
        (fun _ h=>by have h' := congrArg Fin.val h;change (0:Nat)=1 at h';omega)
        (fun t j h=>by
          have eq := congrArg Fin.val h
          have hj := j.isLt
          have ht := t.isLt
          have small (k : Fin 2) : (owner k).val<2 := Fin.cases (motive:=fun k=>(owner k).val<2)
            (by decide) (fun _=>by change (1:Nat)<2; decide) k
          have lt := small j
          change (owner j).val=t.val+1+1 at eq
          omega)) i
    have disExtras (j : Fin (count i)) : ∀ u,gd0 (pick i j)≠atoms i u := by
      obtain ⟨k,h⟩ := hdinc (pick i j)
      rw [h]
      exact sep _ _ (dne i j) _
    have disSponsors (j : Fin (count i)) (z : Fin (hist (pick i j)).arity) : ∀ u,(hist (pick i j)).atoms z≠atoms i u := by
      obtain ⟨k,h⟩ := hs (pick i j) z
      rw [h]
      exact sep _ _ (dne i j) _
    have outside (j : Fin 4) (ne : j≠i) (z : Fin (r j)) : ∀ u,core j z≠atoms i u := by
      obtain ⟨k,h⟩ := incl j z
      rw [h]
      exact sep _ _ ne _
    have coreD (j : Fin 4) (z : Fin (r j)) : core j z≠D w := by
      obtain ⟨k,h⟩ := incl j z
      rw [h]
      exact Ne.symm (dA j k)
    have sponsorD (j : Fin (count i)) (z : Fin (hist (pick i j)).arity) : (hist (pick i j)).atoms z≠D w := by
      obtain ⟨k,h⟩ := hs (pick i j) z
      rw [h]
      exact Ne.symm (dA _ _)
    have spanFin (i : Fin 4) (x : Fin (n+7)→R) (ww : ∀ j,dot (W0 j) x=0)
        (xp : ∀ j,dot (cols i j) x=0)
        (xb : ∀ j,j≠i→∀ u,dot (v (core j u)) x=0)
        (xd : ∀ j,dot (v (gd0 (pick i j))) x=0) : x=(fun _=>0) := by
      have xx : dot (v (D w)) x=0 := by
        simpa only [cols,joinVectors,Fin.addCases_right] using xp (Fin.natAdd (gN i) (0:Fin 1))
      revert xp xb xd
      refine Fin.cases (motive:=fun i=>(∀ j,dot (cols i j) x=0)→
        (∀ j,j≠i→∀ u,dot (v (core j u)) x=0)→(∀ j,dot (v (gd0 (pick i j))) x=0)→x=(fun _=>0)) ?_ ?_ i
      · intro xp xb xd
        have p0 (j : Fin (a+1)) : dot (ref j) x=0 := by
          have z := xp (show Fin (gN 0+1) from Fin.castAdd 1 j)
          change dot (joinVectors ref (fun _ : Fin 1=>v (D w)) (Fin.castAdd 1 j)) x=0 at z
          simpa only [joinVectors,Fin.addCases_left] using z
        exact span x ww (fun j=>by simpa only [ref,joinVectors,Fin.addCases_left] using p0 (Fin.castAdd 1 j))
          (fill x (fun j=>xb 1 (by decide) j.succ) (fun t j=>xb t.succ.succ (Fin.succ_ne_zero _) j.succ))
          (by simpa only [ref,joinVectors,Fin.addCases_right] using p0 (Fin.natAdd a (0:Fin 1)))
          (xd (show Fin (count 0) from (0:Fin 1))) xx
      · intro i
        refine Fin.cases (motive:=fun i=>(∀ j,dot (cols i.succ j) x=0)→
          (∀ j,j≠i.succ→∀ u,dot (v (core j u)) x=0)→(∀ j,dot (v (gd0 (pick i.succ j))) x=0)→x=(fun _=>0)) ?_ ?_ i
        · intro xp xb xd
          have p1 (j : Fin (b sel+1)) : dot (refB j) x=0 := by
            have z := xp (show Fin (gN ((0:Fin 3).succ)+1) from Fin.castAdd 1 j)
            change dot (joinVectors refB (fun _ : Fin 1=>v (D w)) (Fin.castAdd 1 j)) x=0 at z
            simpa only [joinVectors,Fin.addCases_left] using z
          exact span x ww (fun j=>xb 0 (by decide) j.succ)
            (fill x (fun j=>by simpa only [refB,joinVectors,Fin.addCases_left] using p1 (Fin.castAdd 1 j))
              (fun t j=>xb t.succ.succ (fun h=>Fin.succ_ne_zero t (Fin.succ_inj.mp h)) j.succ))
            (xd (show Fin (count ((0:Fin 3).succ)) from (0:Fin 1)))
            (by simpa only [refB,joinVectors,Fin.addCases_right] using p1 (Fin.natAdd (b sel) (0:Fin 1))) xx
        · intro t xp xb xd
          have p2 (j : Fin (b (k t))) : dot (v (B (k t) j.succ)) x=0 := by
            have z := xp (show Fin (gN (t.succ.succ)+1) from Fin.castAdd 1 j)
            change dot (joinVectors (fun j : Fin (b (k t))=>v (B (k t) j.succ)) (fun _ : Fin 1=>v (D w)) (Fin.castAdd 1 j)) x=0 at z
            simpa only [joinVectors,Fin.addCases_left] using z
          exact span x ww (fun j=>xb 0 (Ne.symm (Fin.succ_ne_zero _)) j.succ)
            (fill x (fun j=>xb 1 (fun h=>Fin.succ_ne_zero t (Fin.succ_inj.mp (show (0:Fin 3).succ=t.succ.succ from h)).symm) j.succ)
              (fun u j=>by
                by_cases hu : u=t
                · subst u;exact p2 j
                · exact xb u.succ.succ (fun h=>hu (Fin.succ_inj.mp (Fin.succ_inj.mp h))) j.succ))
            (xd (show Fin (count (t.succ.succ)) from (0:Fin 2)))
            (xd (show Fin (count (t.succ.succ)) from (1:Fin 2))) xx
    obtain ⟨win⟩ := selected_last_activation_stable_family_finish_seven ar r
      (fun t=>W (χ t)) W0 (fun i j=>Lχ _ _ (WL i j)) (fun t=>Z (χ t)) o good
      (fun t=>s (χ t)) K H Q S G (fun t=>sp (χ t)) frχ atoms ac aInj sep α ap am prep F fg fi fA fz
      (D w) (dg w) dA (df w) i st (cols i) stage core ca v ω cz outside (fun j _=>coreD j) coa cc cZ
      (fun j=>gd0 (pick i j)) (fun j=>hg _) (fun j=>hz _) disExtras (fun j=>hd _)
      (fun j=>hist (pick i j)) disSponsors sponsorD (spanFin i)
      (fun D h=>Lχ _ _ (iw D h)) (fun D h j=>Lχ _ _ (iv D h j))
    exact ⟨⟨(fun t=>χ (win.σ t)),strict_steps_compose_sequences χ win.σ cs win.ss,
      win.arity,win.A,win.ag,win.aa,win.af,win.α,win.ap,win.am,win.edges⟩⟩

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
