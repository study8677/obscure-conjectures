import AWGNFourteenthFivePairSelectors
import AWGNTenthActualFourPairsSingletonEnergy
import AWGNPairFirstPhysicalRecycledSevenResidual
import AWGNAntipodalFamilyRecycledProbedMergeSevenResidual
import AWGNFourteenthFivePairsTwoRegularSelectedSevenResidual
import AWGNPairSingletonFirstMergeSevenResidual
import AWGNAntipodalFamilyCompactProbedMergeSevenResidual
import AWGNBoundedNegativeRayTargets
import AWGNEighthActualThreePairsSingletonEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 12000000 in
theorem FivePairsTwoRegularDivergentPacketSevenResidual.first_single_support_step_with_recycled_history {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {L : FivePairsTwoRegularLabelsSevenResidual base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FivePairsTwoRegularDivergentPacketSevenResidual base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (mass : ∀ B∈base,ω B+coordSize (v B)=1)
    (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j k,F i≠L.A j k) (df : ∀ a i,L.D a≠F i)
    (r : Fin 5) (a : Fin 2) (wz : (P.pk r).weight=0)
    (pos : ∀ i,i≠r→0<(P.pk i).weight)
    (act : 0<P.b (Fin.castAdd f r) a) (ina : P.b (Fin.castAdd f r) (other_polar_label a)=0)
    (perp : ∀ i,i≠r→dot (v (L.D a)) (P.pk i).val=0)
    (perpF : ∀ i,dot (v (L.D a)) (y i)=0) :
    let A := appendReservedOwner (L.A r) (L.D a)
    let B := fun (i : Fin 4)=>L.A (spare_four_of_fiveSevenResidual r i)
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ γ : Nat→Fin 3→R,
      (∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (σ t)*s (σ t)*
        zeroSelfDeficit (fun l=>Z (σ t) (A l)) K i j*γ t j/γ t i) 0) ∧
      let U := fun t=>coordinates (fun i=>Z (σ t) (A i)) (γ t)
      (HasTargetDotEdges ((4+f)+1) (fun t=>Fin.cases (U t)
        (Fin.addCases (fun i=>coordinates (fun j=>Z (σ t) (B i j)) ((P.pk (spare_four_of_fiveSevenResidual r i)).α (σ t)))
          (fun i=>Z (σ t) (F i))))) ∨
      (∃ Q : Nat→Fin (n+7)→R,∃ b:R,0<b ∧
        ∃ g : Nat→R,(∀ t,0<g t) ∧
        RealConverges (fun t=>g t/compactSiteWeight (fun _ : Fin 1=>Q t) 0) 0 ∧
        (∀ i,RealConverges (fun t=>s (σ t)/(g t*γ t i)) 0) ∧
        RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z (σ t) (L.A r 1)) 0/
          (g t*γ t (Fin.castAdd 1 (1:Fin 2)))) 0 ∧
        RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z (σ t) (L.D a)) 0/
          (g t*γ t (Fin.natAdd 2 (0:Fin 1)))) (1/(P.b (Fin.castAdd f r) a)) ∧
        (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0*
           orthogonalResidual (P.W (σ t)) (P.frame.2.2.2.2.2.2.2.1 (σ t)) (U t) j)
             (-(b*v (L.D (other_polar_label a)) j))) ∧
        RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0) 0 ∧
        (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0*Q t j)
          (-(b*v (L.D (other_polar_label a)) j))) ∧
        RelativeScoreTail (fun t=>dot (U t) (Z (σ t) (L.D (other_polar_label a))))
          (fun t=>dot (Q t) (Z (σ t) (L.D (other_polar_label a)))) K ∧
        (∀ i : Fin 4,∀ j,(P.pk (spare_four_of_fiveSevenResidual r i)).val j=0) ∧ (∀ i j,y i j=0)) := by
  classical
  intro A B
  let d := other_polar_label a
  let ix := spare_four_of_fiveSevenResidual r
  have nr i := spare_four_of_five_avoidsSevenResidual r i
  have rex {i j : Fin 4} (e : ix i=ix j) : i=j := spare_four_of_five_injectiveSevenResidual r _ _ e
  have cross : dot (v (L.D d)) (v (L.D a))=0 := P.sep _ d a ina act
  have off i j (ne : i≠j) : dot (v (L.D i)) (v (L.D j))=0 := by
    rcases two_polar_label_covers a i with hi|hi
    · rcases two_polar_label_covers a j with hj|hj
      · exact False.elim (ne (hi.trans hj.symm))
      · rw [hi,hj,dot_comm];exact cross
    · rcases two_polar_label_covers a j with hj|hj
      · rw [hi,hj];exact cross
      · exact False.elim (ne (hi.trans hj.symm))
  have vol : (P.pk r).val=(fun j=> -(P.b (Fin.castAdd f r) a * v (L.D a) j)) := by
    have H := P.be (Fin.castAdd f r)
    simp only [Fin.addCases_left] at H
    rwa [two_polar_coordinates_singleton _ _ a ina] at H
  have ap : 0<dot (v (L.A r 0)) (v (L.A r 0)) := by
    apply centroid_heavy_self_positive
    have N := mass _ (L.am r 0)
    rwa [L.az,AwgnFieldToolkit.zero_add] at N
  obtain ⟨J,γ,g,gp,γp,γm,rates,p1,p2,gL,sRoom,aRoom,dRoom⟩ := divergent_pair_with_regular_singleton_recycled_first_sevenResidual
    P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga K0 P.frame
    (L.A r) (L.D a) (L.am r) (L.dm a) (L.ai r) (L.ad a r)
    v ω (L.dz a) (P.pk r) (P.c r) (P.cp r) (P.op r) wz (P.b _ a) act (congrFun vol)
    ap (L.dp a) (L.eo r a) P.iw P.iv
  let η := fun t=>t+J
  have es : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let Hη := fun (f : Nat→R) (c : R) (h : RealConverges f c)=>limit_along_strict_steps f c h η es
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga η es P.frame
  let pc := fun i=>(P.pk (ix i)).rebase η es
  let E : Fin 2→Fin (n+7)→R := Fin.cases (v (L.A r 1)) (fun _ : Fin 1=>v (L.D a))
  have good i : A i∈base := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>A i∈base)
    (fun j=>by simpa only [A,append_reserved_owner_left] using L.am r j)
    (fun j=>by simpa only [A,append_reserved_owner_right] using L.dm a) i
  have ai : Function.Injective A := append_reserved_owner_injective _ _ (L.ai r) (fun i=>Ne.symm (L.ad a r i))
  have dis D (ca : ∀ i,D≠L.A r i) (cd : D≠L.D a) j : D≠A j :=
    Fin.addCases (m:=2) (n:=1) (motive:=fun j=>D≠A j)
      (fun i=>by simpa only [A,append_reserved_owner_left] using ca i)
      (fun i=>by simpa only [A,append_reserved_owner_right] using cd) j
  have EE t i : dot (E i) (orthogonalResidual (P.W (η t)) (P.frame.2.2.2.2.2.2.2.1 (η t))
      (coordinates (fun i=>Z (η t) (A i)) (γ t)))=0 :=
    Fin.cases (motive:=fun i=>dot (E i) (orthogonalResidual (P.W (η t)) (P.frame.2.2.2.2.2.2.2.1 (η t))
      (coordinates (fun i=>Z (η t) (A i)) (γ t)))=0) (p1 t) (fun _=>p2 t) i
  obtain ⟨δ,ds,Q,Ω,x,Ω0,mx,xW,xE,xB,ΩL,xL,xGlobal,ext,rel⟩ := antipodal_family_with_recycled_probed_merge_sevenResidual
    (fun t=>P.W (η t)) P.W0 (fun i j=>Hη _ _ (P.WL i j)) (fun t=>Z (η t)) P.o
    (fun D=>D∈base) (fun t=>s (η t)) K P.H P.Q P.Sa P.Ga (fun t=>sp _) fr A good ai γ γp γm rates
    E B (fun i=>L.am (ix i)) (fun i j=>dis _ (L.aa (ix i) r (nr i) j) (Ne.symm (L.ad a (ix i) j)))
    (fun i j h=>L.aa _ _ (fun e=>h (rex e))) v ω (fun i=>L.az (ix i)) (fun i=>L.l (ix i))
    (fun i=>L.lp (ix i)) (fun i=>L.lz (ix i)) pc F fg (fun i=>dis _ (fa i r) (Ne.symm (df a i)))
    (fun i j=>fa i (ix j)) fi EE (fun D h=>Hη _ _ (P.iw D h)) (fun D h j=>Hη _ _ (P.iv D h j))
  let ψ := fun t=>η (δ t)
  have ps : StrictSteps ψ := strict_steps_compose_sequences η δ es ds
  let Hψ := fun (f : Nat→R) (c : R) (h : RealConverges f c)=>limit_along_strict_steps f c h ψ ps
  let U := fun t=>coordinates (fun i=>Z (ψ t) (A i)) (γ (δ t))
  have extD := ext (L.D d) (L.dm d)
    (dis _ (L.ad d r) (fun h=>other_polar_label_ne a (L.di h)))
  let inv := fun t=>compactSiteWeight (fun _ : Fin 1=>Z (ψ t) (L.D d)) 0
  have xp : dot x (v (L.D d))≤0 :=
    normalized_relative_pair_score_nonpositive (fun t=>dot (U t) (Z (ψ t) (L.D d)))
      Q (fun t=>Z (ψ t) (L.D d)) (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0) inv K Ω 0 x
      (v (L.D d)) extD (fun t=>le_of_lt (compact_weight_positive _ _)) (fun t=>le_of_lt (compact_weight_positive _ _))
      ΩL (by simpa only [L.dz] using Hψ _ _ (P.iw _ (L.dm d))) (by rw [AwgnFieldToolkit.mul_zero])
      xL (fun j=>Hψ _ _ (P.iv _ (L.dm d) j))
  have G := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
  have norm Y (yg : Y∈base) i : dot (P.W0 i) (v Y)=0 := G.2.1 Y yg _ _
    (fun t=>le_of_lt (compact_weight_positive _ _)) (fun t=>compact_weight_profile_mass _ _) (P.iv Y yg) i
  let Head := joinVectors P.W0 (fun i=>v (L.A i 0))
  have HI := AwgnFieldProjection.independent_orthogonal_join P.W0 (fun i=>v (L.A i 0)) G.1 L.ee
    (fun i j=>norm _ (L.am j 0) i)
  have Dn i j : dot (Head i) (v (L.D j))=0 := Fin.addCases
    (motive:=fun i=>dot (Head i) (v (L.D j))=0)
    (fun i=>by simpa only [Head,joinVectors,Fin.addCases_left] using norm _ (L.dm j) i)
    (fun i=>by simpa only [Head,joinVectors,Fin.addCases_right] using L.eo i j) i
  have own : dot (v (L.A r 0)) x=0 := by
    have H := xE 0
    change dot (v (L.A r 1)) x=0 at H
    rw [show v (L.A r 1)=(fun j=>(-(P.c r))*v (L.A r 0) j) by funext j;rw [P.op];grind only,
      dot_scale_left_real] at H
    have nz : -(P.c r)≠0 := by have X:=P.cp r;grind only
    have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) nz
    have B := congrArg (fun z:R=>z*(1/(-(P.c r)))) H
    grind only
  have xN i : dot (Head i) x=0 := by
    refine Fin.addCases (motive:=fun i=>dot (Head i) x=0) ?_ ?_ i
    · intro j;simpa only [Head,joinVectors,Fin.addCases_left] using xW j
    · intro j
      rcases spare_four_of_five_coversSevenResidual r j with h|⟨b,h⟩
      · simpa only [Head,joinVectors,Fin.addCases_right,h] using own
      · simpa only [Head,joinVectors,Fin.addCases_right,h] using xB b 0
  obtain ⟨c,c0,xe⟩ := two_polar_active_perp_negative_inactive_ray (h:=n+5) Head HI (fun a=>v (L.D a))
    L.dd Dn L.dp off a x xN (xE 1) (by rw [dot_comm];exact xp)
  let ray := v (L.D d)
  have smallB i : ∃ c:R,0≤c ∧ ∀ j,(P.pk (ix i)).val j= -(c*ray j) := by
    have X := P.be (Fin.castAdd f (ix i))
    simp only [Fin.addCases_left] at X
    exact two_polar_negative_combination_perp_is_single_ray _ L.dp off a _ (perp _ (nr i)) _ (P.b0 _) X
  have smallF i : ∃ c:R,0≤c ∧ ∀ j,y i j= -(c*ray j) := by
    have X := P.be (Fin.natAdd 5 i)
    simp only [Fin.addCases_right] at X
    exact two_polar_negative_combination_perp_is_single_ray _ L.dp off a _ (perpF i) _ (P.b0 _) X
  let cb := fun i=>Classical.choose (smallB i)
  let cf := fun i=>Classical.choose (smallF i)
  let raw : Nat→Fin ((4+f)+1)→Fin (n+7)→R := fun t=>Fin.cases (U t)
    (Fin.addCases (fun i=>coordinates (fun j=>Z (ψ t) (B i j)) ((P.pk (ix i)).α (ψ t))) (fun i=>Z (ψ t) (F i)))
  let qB := fun t i=>orthogonalResidual (fun j=>P.W (ψ t) ((P.pk (ix i)).p j))
    ((P.pk (ix i)).h (ψ t)) (coordinates (fun j=>Z (ψ t) (B i j)) ((P.pk (ix i)).α (ψ t)))
  let proj : Nat→Fin ((4+f)+1)→Fin (n+7)→R := fun t=>Fin.cases (Q t) (Fin.addCases (qB t) (fun i=>Z (ψ t) (F i)))
  refine ⟨ψ,ps,(fun t=>γ (δ t)),(fun t i=>γp _ i),(fun t=>γm _),?_,?_⟩
  · intro i j
    exact limit_along_strict_steps _ _ (rates i j) δ ds
  · by_cases oc : 0<Ω
    · left
      let cc : Fin ((4+f)+1)→R := Fin.cases c (Fin.addCases cb cf)
      let ww : Nat→Fin ((4+f)+1)→R := fun t=>Fin.cases
        (compactSiteWeight (fun _ : Fin 1=>Q t) 0)
        (Fin.addCases (fun i=>compactSiteWeight (fun _ : Fin 1=>qB t i) 0) (fun _ : Fin f=>(1:R)))
      let ww0 : Fin ((4+f)+1)→R := Fin.cases Ω (Fin.addCases (fun i=>(P.pk (ix i)).weight) (fun _ : Fin f=>(1:R)))
      have c0tail i : 0≤(Fin.addCases cb cf : Fin (4+f)→R) i := Fin.addCases
        (motive:=fun i=>0≤(Fin.addCases cb cf : Fin (4+f)→R) i)
        (fun i=>by simpa only [Fin.addCases_left] using (Classical.choose_spec (smallB i)).1)
        (fun i=>by simpa only [Fin.addCases_right] using (Classical.choose_spec (smallF i)).1) i
      have wptail i : 0<(Fin.addCases (fun i=>(P.pk (ix i)).weight) (fun _ : Fin f=>(1:R)) : Fin (4+f)→R) i := Fin.addCases
        (motive:=fun i=>0<(Fin.addCases (fun i=>(P.pk (ix i)).weight) (fun _ : Fin f=>(1:R)) : Fin (4+f)→R) i)
        (fun i=>by simpa only [Fin.addCases_left] using pos _ (nr i))
        (fun i=>by simp only [Fin.addCases_right];grind only) i
      apply bounded_relative_scores_on_common_negative_ray raw proj K ww ww0 cc ray
      · exact Fin.cases (motive:=fun i=>0≤cc i) c0 (fun i=>c0tail i)
      · exact Fin.cases (motive:=fun i=>0<ww0 i) oc (fun i=>wptail i)
      · intro i
        refine Fin.cases (motive:=fun i=>RealConverges (fun t=>ww t i) (ww0 i)) ΩL ?_ i
        intro j
        refine Fin.addCases (motive:=fun j=>RealConverges (fun t=>ww t j.succ) (ww0 j.succ)) ?_ ?_ j
        · intro p
          simpa only [ww,ww0,Fin.cases_succ,Fin.addCases_left,qB,B,ix,id] using Hψ _ _ ((P.pk (ix p)).weightL)
        · intro q
          simpa only [ww,ww0,Fin.cases_succ,Fin.addCases_right] using limit_const (1:R)
      · intro i j
        refine Fin.cases (motive:=fun i=>RealConverges (fun t=>ww t i*proj t i j) (-(cc i*ray j))) ?_ ?_ i
        · change RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0*Q t j) (-(c*ray j))
          have eq : x j= -(c*ray j) := xe j
          rw [←eq]
          exact xL j
        · intro k
          refine Fin.addCases (motive:=fun k=>RealConverges (fun t=>ww t k.succ*proj t k.succ j) (-(cc k.succ*ray j))) ?_ ?_ k
          · intro i
            simp only [ww,proj,cc,Fin.cases_succ,Fin.addCases_left]
            have eq : (P.pk (ix i)).val j= -(cb i*ray j) := (Classical.choose_spec (smallB i)).2 j
            rw [←eq]
            simpa only [qB,B,ix,id] using Hψ _ _ ((P.pk (ix i)).valL j)
          · intro i
            simp only [ww,proj,cc,Fin.cases_succ,Fin.addCases_right,Lean.Grind.Semiring.one_mul]
            have eq : y i j= -(cf i*ray j) := (Classical.choose_spec (smallF i)).2 j
            rw [←eq]
            exact Hψ _ _ (P.yf i j)
      · exact rel
    · right
      have oz : Ω=0 := by grind only
      have cp : 0<c := by
        by_cases pc : 0<c
        · exact pc
        · have cc : c=0 := by grind only
          have zx : x=(fun _=>0) := by funext j;rw [xe j,cc];grind only
          rw [oz,zx] at mx
          simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mx
          grind only
      have nrel (i : Fin (4+f)) (vv : Nat→Fin (n+7)→R) (w : Nat→R) (q : R)
          (z : Fin (n+7)→R) (e : ∀ t,proj t i.succ=vv t)
          (wn : ∀ t,0≤w t) (wL : RealConverges w q)
          (zL : ∀ j,RealConverges (fun t=>w t*vv t j) (z j)) : dot x z≤0 := by
        have K' : RelativeScoreTail (fun t=>dot (raw t 0) (raw t i.succ))
            (fun t=>dot (Q t) (vv t)) K := by
          have e' : (fun t=>dot (proj t 0) (proj t i.succ))=(fun t=>dot (Q t) (vv t)) := by
            funext t
            rw [e t]
            rfl
          rw [←e']
          exact rel 0 i.succ (Ne.symm (Fin.succ_ne_zero i))
        exact normalized_relative_pair_score_nonpositive _ Q vv (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0)
          w K Ω q x z K' (fun t=>le_of_lt (compact_weight_positive _ _)) wn ΩL wL
          (by rw [oz,AwgnFieldToolkit.zero_mul]) xL zL
      have force z (w : dot x z≤0) (d0 : R) (v0 : 0≤d0) (eq : ∀ j,z j= -(d0*ray j)) : ∀ j,z j=0 := by
        have D : 0<dot ray ray := L.dp d
        rw [funext xe,funext eq,show (fun j=> -(c*v (L.D (other_polar_label a)) j))=(fun j=>(-c)*ray j) by
          funext j;dsimp [ray,d];grind only,
          show (fun j=> -(d0*ray j))=(fun j=>(-d0)*ray j) by funext j;grind only,
          dot_scale_left_real,dot_scale_right_real] at w
        have dz : d0=0 := by
          by_cases p : d0=0
          · exact p
          · have H := AwgnFieldToolkit.mul_pos cp (AwgnFieldToolkit.mul_pos (show 0<d0 by grind only) D)
            grind only
        intro j
        rw [eq,dz,AwgnFieldToolkit.zero_mul]
        grind only
      have Bz (i : Fin 4) : ∀ j,(P.pk (ix i)).val j=0 := by
        let w := fun t=>compactSiteWeight (fun _ : Fin 1=>qB t i) 0
        have wL : RealConverges w (P.pk (ix i)).weight := Hψ _ _ (P.pk (ix i)).weightL
        have l j : RealConverges (fun t=>w t*qB t i j) ((P.pk (ix i)).val j) :=
          Hψ _ _ ((P.pk (ix i)).valL j)
        have p := nrel (Fin.castAdd f i) (fun t=>qB t i) w _ _ (fun t=>by simp only [proj,Fin.cases_succ,Fin.addCases_left])
          (fun t=>le_of_lt (compact_weight_positive _ _)) wL l
        exact force _ p (cb i) (Classical.choose_spec (smallB i)).1 (Classical.choose_spec (smallB i)).2
      have Fz (i : Fin f) : ∀ j,y i j=0 := by
        have l j : RealConverges (fun t=>(1:R)*Z (ψ t) (F i) j) (y i j) := by
          simpa only [Lean.Grind.Semiring.one_mul] using Hψ _ _ (P.yf i j)
        have p := nrel (Fin.natAdd 4 i) (fun t=>Z (ψ t) (F i)) (fun _=>1) _ _
          (fun t=>by simp only [proj,Fin.cases_succ,Fin.addCases_right]) (fun _=>by grind only) (limit_const 1) l
        exact force _ p (cf i) (Classical.choose_spec (smallF i)).1 (Classical.choose_spec (smallF i)).2
      have nzero : ∃ j,x j≠0 := by
        by_cases est : ∃ j,x j≠0
        · exact est
        · exfalso
          have zx : x=(fun _=>0) := by
            funext j
            apply Classical.byContradiction
            intro h
            exact est ⟨j,h⟩
          rw [oz,zx] at mx
          simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mx
          grind only
      obtain ⟨j,jn⟩ := nzero
      have gap : RealConverges (fun t=>g (δ t)/compactSiteWeight (fun _ : Fin 1=>Q t) 0) 0 :=
        vanishing_to_nonzero_scale_ratio
          (fun t=>orthogonalResidual (P.W (ψ t)) (P.frame.2.2.2.2.2.2.2.1 (ψ t)) (U t) j)
          (fun t=>g (δ t)) (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0) _ jn
          (fun t=>compact_weight_positive _ _) (limit_along_strict_steps _ _ (gL j) δ ds) (xGlobal j)
      refine ⟨Q,c,cp,(fun t=>g (δ t)),(fun t=>gp _),gap,
        (fun i=>limit_along_strict_steps _ _ (sRoom i) δ ds),
        limit_along_strict_steps _ _ aRoom δ ds,limit_along_strict_steps _ _ dRoom δ ds,
        ?_,by simpa only [←oz] using ΩL,?_,extD,Bz,Fz⟩
      · intro j
        simpa only [←xe j] using xGlobal j
      · intro j
        simpa only [←xe j] using xL j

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
