import AWGNEighthPairRegularFullSupportRouting
import AWGNPhysicalPairRegularCoveringPacketFour
import AWGNEighthRegularSpanningSelector

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 7800000 in
theorem eighth_pair_regular_bounded_or_full_support {m n k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WI : CoordinateIndependent W0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (B : Fin 3→CentroidBlock m) (F : Fin k→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (ins : Function.Injective (pairRegularSites A B))
    (cover : ∀ i,(∀ j,o i≠pairRegularSites A B j)→∃ j,o i=F j)
    (ba : ∀ i j,B i≠A j) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (v : CentroidBlock m→Fin (n+4)→R) (ω : CentroidBlock m→R)
    (cA : R) (cAp : 0<cA) (oppA : ∀ j,v (A 1) j= -(cA*v (A 0) j))
    (s : Nat→R) (K H Q S G : R) (ps : ∀ t,0<s t) (sL : RealConverges s 0) (K0 : 0≤K) (Qp : 0<Q) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (w : Nat→CentroidBlock m→R) (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D,good D→RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D,good D→∀ j,RealConverges (fun t=>w t D*Z t D j) (v D j))
    (mass : ∀ D,good D→ω D+coordSize (v D)=1)
    (az : ∀ i,ω (A i)=0) (opp : dot (v (A 1)) (v (A 0))<0)
    (bz : ∀ i,ω (B i)=0) (VI : CoordinateIndependent (fun i=>v (B i)))
    (off : ∀ i j,i≠j→dot (v (B i)) (v (B j))≤0)
    (an : ∀ i,dot (W0 i) (v (A 0))=0)
    (bn : ∀ i j,dot (W0 i) (v (B j))=0)
    (abor : ∀ i,dot (v (A 0)) (v (B i))=0)
    (f : Fin k→Fin (n+4)→R) (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fn : ∀ i j,dot (W0 j) (f i)=0) (afor : ∀ i,dot (v (A 0)) (f i)=0) :
    (∃ τ : Nat→Nat,StrictSteps τ ∧ ∃ θ : Nat→Fin 5→R,
      (∀ t i,0≤θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges (k+1) (fun t=>Fin.cases
        (coordinates (fun j=>Z (τ t) (pairRegularSites A B j)) (θ t)) (fun i=>Z (τ t) (F i)))) ∨
    (∃ τ : Nat→Nat,StrictSteps τ ∧ ∃ α : Nat→Fin 2→R,
       (∀ t i,0<α t i) ∧ (∀ t,finSum (α t)=1) ∧
       let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
       ∃ k0 : Nat,∃ p : Fin k0→Fin n,∃ hp : ∀ t,CoordinateIndependent (fun i=>W (τ t) (p i)),
       ∃ LA : Nat→R,∃ probe : Nat→Fin (n+4)→R,∃ x : Fin (n+4)→R,∃ c : Fin 3→R,
       let P := fun t=>orthogonalResidual (fun i=>W (τ t) (p i)) (hp t) (U t)
       let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
       (∀ t,0≤LA t) ∧ (∀ t i,centroidRawProfile (Z (τ t) (A i))≤LA t*α t i) ∧
       RealConverges (fun t=>s (τ t)*s (τ t)*LA t*finSum
         (fun i=>α t i*centroidRawProfile (Z (τ t) (A i)))) 0 ∧
       (∀ i,(∃ j,o i=A j)→∃ j,p j=i) ∧
       (∀ t,dot (probe t) (P t)=0) ∧ (∀ j,RealConverges (fun t=>probe t j) (v (A 0) j)) ∧
       (∀ i,dot (W0 i) x=0) ∧ RealConverges q 0 ∧ (∀ j,RealConverges (fun t=>q t*P t j) (x j)) ∧
       0<dot x x ∧ (∀ i,0≤c i) ∧ x=(fun j=> -(coordinates (fun i=>v (B i)) c j)) ∧
       (∀ i j,c i=0→0<c j→dot (v (B i)) (v (B j))=0) ∧
       (∃ i,c i=0) ∧ (∀ i,0<c i→∀ j,dot (v (B i)) (f j)=0) ∧
       (∀ i,RelativeScoreTail (fun t=>dot (U t) (Z (τ t) (B i))) (fun t=>dot (P t) (Z (τ t) (B i))) K)) := by
  have fr' := fr
  obtain ⟨sh,s0,H0,_,S0,G0,og,hW,_,_,_,gc,gcD,small,gs,xs,cap⟩ := fr'
  obtain ⟨τ,τs,r,p,ρ,po,pc,h,α,α0,α1,LA,LA0,αp,major,shr,a,e,bcoef,a0,aL,_,_,_,_,_,err,_,probe,probeOrth,probeLim,L,x,L0,qL,xL,mas,xW,xA⟩ :=
    physical_single_pair_regular_covering_packet_four W W0 hW WL o A Z good og ag s K H Q S G s0 H0 Qp S0 G0
      w ω v w0 wl vl mass az opp sh gc gcD small gs xs cap
  let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
  let P := fun t=>orthogonalResidual (fun i=>W (τ t) (p i)) (h t) (U t)
  let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  let z := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) (B i)) 0
  let SL := fun (X : Nat→R) (a : R) (H : RealConverges X a)=>limit_along_strict_steps X a H τ τs
  have zb i := inverse_profile_preserves_limits (fun t (_ : Fin 1)=>Z (τ t) (B i)) (fun t=>w (τ t) (B i))
    0 (ω (B i)) (v (B i)) (fun t=>w0 _ _) (SL _ _ (wl _ (bg i)))
    (fun j=>SL _ _ (vl _ (bg i) j)) (mass _ (bg i))
  have zL i : RealConverges (fun t=>z t i) 0 := by simpa only [bz] using (zb i).1
  have pb i j : RealConverges (fun t=>z t i*Z (τ t) (B i) j) (v (B i) j) := (zb i).2 j
  have bPol i : dot (v (B i)) x≤0 := by
    rw [dot_comm]
    exact compact_polar_from_relative_scores U P (fun t=>Z (τ t) (B i)) q (fun t=>z t i) a K L 0 x (v (B i))
      qL (zL i) (by grind only) (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      aL xL (pb i) (fun t=>(err t _ (bg i) (ba i)).1) (fun t=>(err t _ (bg i) (ba i)).2)
  have bfPol i j : dot (v (B i)) (f j)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z (τ t) (B i)) (fun t=>Z (τ t) (F j)) (fun t=>z t i)
      (v (B i)) (f j) K (fun _=>le_of_lt (compact_weight_positive _ _)) (zL i) (pb i) (fun l=>SL _ _ (fl j l))
      (fun t=>cap _ _ _ (bg i) (fg j) (Ne.symm (fb j i)))
  have apos : 0<dot (v (A 0)) (v (A 0)) :=
    centroid_heavy_self_positive _ (by simpa only [az,AwgnFieldToolkit.zero_add] using mass _ (ag 0))
  obtain ⟨Head,HI,norm⟩ : ∃ E : Fin (n+1)→Fin (n+4)→R,CoordinateIndependent E ∧
      ∀ x : Fin (n+4)→R,(∀ j,dot (W0 j) x=0)→dot (v (A 0)) x=0→∀ j,dot (E j) x=0 := by
    have H := one_extra_reference_for_normal_compression (n:=n) (d:=3) W0 (v (A 0)) WI apos an
    exact ⟨_,H.1,H.2⟩
  have rel (J : CentroidBlock m) (jg : good J) (ja : ∀ i,J≠A i) :
      RelativeScoreTail (fun t=>dot (U t) (Z (τ t) J)) (fun t=>dot (P t) (Z (τ t) J)) K :=
    ⟨fun t=>(err t _ jg ja).1,a,(fun _=>0),a0,(fun _=>AwgnFieldToolkit.le_refl),aL,limit_const 0,
      fun t=>by rw [AwgnFieldToolkit.add_zero];exact (err t _ jg ja).2⟩
  obtain bounded|⟨Lz,xP,c,c0,ant,sep,pol⟩ := single_macro_spanning_regular_dispatch (h:=n+1) (d:=3)
    Head HI (fun i=>v (B i)) VI (fun i j=>norm _ (fun l=>bn l j) (abor j) i) off U P (fun t i=>Z (τ t) (F i))
    L K q x f L0 (fun _=>le_of_lt (compact_weight_positive _ _)) qL xL (fun i j=>SL _ _ (fl i j))
    (norm _ xW xA) (fun i=>norm _ (fn i) (afor i)) mas bPol bfPol (fun i=>rel _ (fg i) (fa i))
  · left
    let θ := fun t=>pairRegularSites (α t) (fun _ : Fin 3=>(0:R))
    have θ0 t : ∀ i,0≤θ t i := by
      refine Fin.addCases (motive:=fun i=>0≤θ t i) ?_ ?_
      · intro i;change 0≤θ t (pairRegularA i);simpa only [θ,pairRegular_A] using le_of_lt (αp t i)
      · intro i;change 0≤θ t (pairRegularB i);simp only [θ,pairRegular_B];exact AwgnFieldToolkit.le_refl
    have θ1 t : finSum (θ t)=1 := by
      rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=3)]
      change finSum (fun i=>θ t (pairRegularA i))+finSum (fun i=>θ t (pairRegularB i))=_
      simp only [θ,pairRegular_A,pairRegular_B,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero,α1]
    have E t : coordinates (fun j=>Z (τ t) (pairRegularSites A B j)) (θ t)=U t := by
      have Zt : (fun j=>Z (τ t) (pairRegularSites A B j))=pairRegularSites (fun i=>Z (τ t) (A i)) (fun i=>Z (τ t) (B i)) := by
        funext j
        refine Fin.addCases (m:=2) (n:=3) (motive:=fun j=>Z (τ t) (pairRegularSites A B j)=
          pairRegularSites (fun i=>Z (τ t) (A i)) (fun i=>Z (τ t) (B i)) j) ?_ ?_ j
        · intro i;change Z (τ t) (pairRegularSites A B (pairRegularA i))=
            pairRegularSites (fun i=>Z (τ t) (A i)) _ (pairRegularA i)
          simp only [pairRegular_A]
        · intro i;change Z (τ t) (pairRegularSites A B (pairRegularB i))=
            pairRegularSites (fun i=>Z (τ t) (A i)) _ (pairRegularB i)
          simp only [pairRegular_B]
      rw [Zt];dsimp only [θ]
      rw [pair_regular_coordinates]
      funext j
      change U t j+coordinates (fun i=>Z (τ t) (B i)) (fun _=>0) j=U t j
      simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
    exact ⟨τ,τs,θ,θ0,θ1,by simpa only [E]⟩
  · have q0 : RealConverges q 0 := by simpa only [Lz] using qL
    by_cases pp : ∀ i,0<c i
    · left
      have fd i j : F i≠pairRegularSites A B j := by
        refine Fin.addCases (m:=2) (n:=3) (motive:=fun j=>F i≠pairRegularSites A B j) ?_ ?_ j
        · intro l;change F i≠pairRegularSites A B (pairRegularA l)
          simpa only [pairRegular_A] using fa i l
        · intro l;change F i≠pairRegularSites A B (pairRegularB l)
          simpa only [pairRegular_B] using fb i l
      have frame := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ τs fr
      obtain ⟨J,θ,tp,tm,fz,score⟩ := eighth_pair_regular_divergent_interior_route
        (fun t=>W (τ t)) W0 WI (fun i j=>SL _ _ (WL i j))
        (fun t=>Z (τ t)) o good A B F ag bg fg fd ins cover v ω (fun t=>s (τ t)) K H Q S G K0 frame
        (fun t=>ps _) (SL _ _ sL) (fun t=>w (τ t)) (fun t=>w0 _) (fun D g=>SL _ _ (wl D g))
        (fun D g j=>SL _ _ (vl D g j)) mass az cA cAp oppA bz VI an bn abor f
        (fun i j=>SL _ _ (fl i j)) fn afor r p h α αp α1 LA LA0 major shr probe probeLim x xW xP
        c pp ant (fun i j=>pol i (pp i) j) probeOrth q0 xL (fun i=>rel _ (bg i) (ba i))
      let σ := fun t=>τ (t+J)
      have ss : StrictSteps σ := by
        intro t
        change τ (t+J)<τ (t+1+J)
        rw [show t+1+J=t+J+1 by omega]
        exact τs (t+J)
      let V : Nat→Fin (k+1)→Fin (n+4)→R := fun t=>Fin.cases (coordinates (fun j=>Z (σ t) (pairRegularSites A B j)) (θ t)) (fun i=>Z (σ t) (F i))
      have FZ i j : RealConverges (fun t=>Z (σ t) (F i) j) 0 := by
        simpa only [fz i j] using limit_along_strict_steps _ _ (fl i j) σ ss
      have lim i j (ne : i≠j) : RealConverges (fun t=>dot (V t i) (V t j)) 0 := by
        revert ne
        refine Fin.cases (fun j=>?_) (fun i j=>?_) i j
        · exact Fin.cases (fun ne=>False.elim (ne rfl)) (fun j _=>score j) j
        · refine Fin.cases (fun _=>?_) (fun j _=>?_) j
          · simpa only [V,Fin.cases_succ,Fin.cases_zero,dot_comm (Z _ (F i))] using score i
          · have L := limit_dot _ _ _ _ (FZ i) (FZ j)
            simpa only [V,Fin.cases_succ,AwgnFieldProjection.dot_zero_right] using L
      have ed := target_dot_edges_of_compression V (fun _ (_ : Fin 0)=>0) (fun _=>0) lim
        (fun _ _ _=>by rw [AwgnFieldProjection.dot_zero_right];exact AwgnFieldToolkit.le_refl)
      exact ⟨σ,ss,θ,fun t i=>le_of_lt (tp t i),tm,by simpa only [Nat.sub_zero] using ed⟩
    · right
      have cz : ∃ i,c i=0 := by
        classical
        by_cases W : ∃ i,c i=0
        · exact W
        · exact False.elim (pp (fun i=>by have H:=c0 i;have J: c i≠0 :=fun e=>W ⟨i,e⟩;grind only))
      exact ⟨τ,τs,α,αp,α1,r,p,h,LA,probe,x,c,LA0,major,shr,pc,probeOrth,probeLim,xW,q0,xL,
        xP,c0,ant,sep,cz,pol,fun i=>rel _ (bg i) (ba i)⟩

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
