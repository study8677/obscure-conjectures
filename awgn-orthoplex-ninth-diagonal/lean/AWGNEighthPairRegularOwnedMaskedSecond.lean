import AWGNEighthPairRegularMaskedSecondRoute
import AWGNPairRegularVirtualPhysicalCoefficient
import AWGNNestedMacroCrossDeficitDominates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 13000000 in
theorem eighth_pair_regular_owned_masked_second {m n r b k : Nat}
    (sizes : r+b=3)
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (WI : CoordinateIndependent W0)
    (E : Fin (r+1)→Fin (n+4)→R) (EI : CoordinateIndependent E)
    (EW : ∀ i j,dot (W0 i) (E j)=0)
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (B : Fin 3→CentroidBlock m) (F : Fin (k+1)→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (inj : Function.Injective (pairRegularSites A B))
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (S : Fin r→Fin 3) (T : Fin b→Fin 3) (Si : Function.Injective S) (Ti : Function.Injective T)
    (part : ∀ i,(∃ j,i=S j) ∨ ∃ j,i=T j) (dis : ∀ i j,S i≠T j)
    (s w LA : Nat→R) (K H Q S0 G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S0 G)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0) (wL : RealConverges w 0)
    (wp : ∀ t,0<w t) (α : Nat→Fin 2→R) (am : ∀ t,finSum (α t)=1)
    (LA0 : ∀ t,0≤LA t)
    (major : ∀ t i,centroidRawProfile (Z t (A i))≤LA t*α t i)
    (shr : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0)
    (v : Fin 3→Fin (n+4)→R) (VI : CoordinateIndependent v)
    (vn : ∀ i j,dot (W0 i) (v j)=0) (ve : ∀ i j,dot (E i) (v (T j))=0)
    (vv : ∀ i j,i≠j→dot (v i) (v j)≤0)
    (f : Fin (k+1)→Fin (n+4)→R) (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fn : ∀ i j,dot (W0 i) (f j)=0) (fe : ∀ i j,dot (E i) (f j)=0)
    (covers : ∀ i,(∀ j,o i≠pairRegularSites A B j)→∃ j,o i=F j)
    (a x : Fin (n+4)→R) (c : Fin r→R) (cp : ∀ i,0<c i)
    (ant : x=(fun j=> -(coordinates (fun i=>v (S i)) c j)))
    (E0 : ∀ j,E 0 j=a j/dot a a) (ES : ∀ i,E i.succ=v (S i))
    (Owned : Nat→Fin (n+4)→R) :
    let hw := fr.2.2.2.2.2.2.2.1
    let z := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (B i)) 0
    let M := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    normalizedPhysicalPairPacket W hw (fun t i=>Z t (A i)) s α w a x →
    (∀ j,RealConverges (fun t=>w t*Owned t j) (x j)) →
    (∀ i,RelativeScoreTail (fun t=>dot (M t) (Z t (B i)))
      (fun t=>dot (Owned t) (Z t (B i))) K) →
    (∀ i,RealConverges (fun t=>z t i) 0) →
    (∀ i j,RealConverges (fun t=>z t i*Z t (B i) j) (v i j)) →
    ∃ J : Nat,∃ α' : Nat→Fin 2→R,∃ β βhat : Nat→Fin 3→R,∃ D : Fin 3→R,
      (∀ t i,0<α' t i ∧ α (t+J) i≤2*α' t i ∧ α' t i≤2*α (t+J) i) ∧
      (∀ t i,0≤β t i ∧ β t i≤βhat t i ∧ 0<βhat t i) ∧
      (∀ t i,(∀ j,S j≠i)→β t i=0) ∧ (∀ t i,βhat t (S i)=β t (S i)) ∧
      (∀ i,0<D i) ∧ (∀ i,RealConverges (fun t=>w (t+J)*βhat t i/z (t+J) i) (D i)) ∧
      let raw := fun t=>pairRegularSites (α' t) (β t)
      let N := fun t=>finSum (raw t)
      let η := fun t i=>raw t i/N t
      let U := fun t=>coordinates (fun j=>Z (t+J) (pairRegularSites A B j)) (η t)
      let P := fun t=>orthogonalResidual (W (t+J)) (hw (t+J)) (U t)
      let g := fun t=>w (t+J)*N t
      (∀ t i,0≤η t i) ∧ (∀ t,finSum (η t)=1) ∧
      (∀ t i,dot (E i) (P t)=0) ∧
      (∀ j,RealConverges (fun t=>g t*P t j) 0) ∧
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      (HasTargetDotEdges (k+2) (fun t=>Fin.cases (U (σ t)) (fun i=>Z (σ t+J) (F i))) ∨
      ∃ q : Nat→R,∃ y : Fin (n+4)→R,∃ c : Fin b→R,
        (∀ t,0<q t) ∧ RealConverges q 0 ∧ (∀ i,0≤c i) ∧ 0<dot y y ∧
        y=(fun j=> -(coordinates (fun i=>v (T i)) c j)) ∧
        (∀ i j,c i=0→0<c j→dot (v (T i)) (v (T j))=0) ∧
        (∀ i,0<c i→∀ j,dot (v (T i)) (f j)=0) ∧
        (∀ j,RealConverges (fun t=>q t*P (σ t) j) (y j)) ∧
        RealConverges (fun t=>g (σ t)/q t) 0 ∧
        ∀ i,RealConverges (fun t=>q t*z (σ t+J) (T i)*(K-dot (U (σ t)) (Z (σ t+J) (B (T i))))) (-(dot y (v (T i))))) := by
  intro hw z M PA ownedL rel zL vL
  have zp (t : Nat) (i : Fin 3) : 0<z t i := compact_weight_positive _ _
  have can t i : z t i*centroidRawProfile (Z t (B i))=1 := compact_weight_profile_mass _ _
  have rz i : RealConverges (fun t=>s t/z t i) 0 := by
    have Eq t : s t/z t i=s t*centroidRawProfile (Z t (B i)) := by
      have P:=zp t i
      have I := div_mul_cancel (a:=s t) (show z t i≠0 by grind only)
      have J := div_mul_cancel (a:=1) (show z t i≠0 by grind only)
      have H := can t i
      grind only
    simpa only [Eq] using fr.1 _ (bg i)
  have ap := PA.1
  have sa := PA.2.2.2.1
  have sw : RealConverges (fun t=>s t/w t) 0 := by
    apply nested_room_from_pointwise_comparison s (fun t=>w t*α t 0) w 1
      (fun t=>le_of_lt (sp t)) (fun t=>mul_pos (wp t) (ap t 0)) wp (by grind only) ?_ (sa 0)
    intro t
    have U := nonnegative_finSum_term_le (α t) (fun i=>le_of_lt (ap t i)) 0
    rw [am t] at U
    have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_left U (le_of_lt (wp t))
    grind only
  have AB j := nested_fine_macro_deficit_limit M (fun t=>Z t (B j)) Owned (fun t=>Z t (B j))
    w (fun t=>z t j) K x (v j) (fun t=>le_of_lt (wp t)) (fun t=>le_of_lt (zp t j))
    wL (zL j) ownedL (vL j) (rel j)
  have VL i := raw_normal_compact_limit_preserved W W0 hw WI WL (fun t=>Z t (B i)) (fun t=>z t i)
    (v i) (fun j=>vn j i) (vL i)
  obtain ⟨J,α',β,βhat,D,aBox,bBox,b0,bE,Dp,DL,tm,ort,_,gL⟩ := pair_regular_active_support_physical_balance
    W hw (fun t i=>Z t (A i)) (fun t i=>Z t (B i)) v S Si a x c cp ant E EI E0 ES s w z α wp zp am PA VL
  let Sh := fun (f : Nat→R) (c : R) (P : RealConverges f c)=>convergence_after_common_tail f c P J
  obtain ⟨C,Cp,bulk⟩ := finite_receiver_profiles_have_uniform_bound Z F f fl
  have cov t i (ne : ∀ j,o i≠pairRegularSites A B j) : centroidRawProfile (Z t (o i))≤C := by
    obtain ⟨j,e⟩:=covers i ne
    rw [e]
    exact bulk t j
  let frJ := physical_mixed_frame_tail_shift Z W o good s K H Q S0 G J fr
  obtain ⟨I,eps,ep,eL,coeff⟩ := pair_regular_virtual_physical_coefficient_packet
    (fun t=>W (t+J)) (fun t=>Z (t+J)) o good A B ag bg inj C (le_of_lt Cp) (fun t=>cov _)
    (fun t=>s (t+J)) (fun t=>w (t+J)) (fun t=>LA (t+J)) (fun t=>α (t+J)) α' β βhat (fun t=>z (t+J))
    K H Q S0 G frJ (fun t=>sp _) (fun t=>wp _) (fun t=>zp _)
    (fun t i=>(bBox t i).2.2) (fun t i=>(bBox t i).1) (fun t i=>(bBox t i).2.1)
    (fun t=>ap _) (fun t i=>(aBox t i).1) (fun t=>am _) (fun t i=>(aBox t i).2.1) (fun t i=>(aBox t i).2.2)
    D (fun j=> -(dot x (v j))) v Dp (fun t=>LA0 _) (fun t=>major _) (Sh _ _ shr)
    (Sh _ _ sL) (Sh _ _ wL) (fun i=>Sh _ _ (zL i)) (Sh _ _ sw) (fun i=>Sh _ _ (sa i)) (fun i=>Sh _ _ (rz i))
    DL (fun i=>Sh _ _ (AB i)) (fun i j=>Sh _ _ (vL i j)) (fun t=>can _)
  let J' := I+J
  let ash := fun t=>α' (t+I)
  let bs := fun t=>β (t+I)
  let bh := fun t=>βhat (t+I)
  let g := fun t=>w (t+J')*finSum (pairRegularSites (ash t) (bs t))
  have assoc t : t+I+J=t+J' := Nat.add_assoc t I J
  let frZ := physical_mixed_frame_tail_shift Z W o good s K H Q S0 G J' fr
  let SZ := fun (f : Nat→R) (c : R) (P : RealConverges f c)=>convergence_after_common_tail f c P J'
  let SI := fun (f : Nat→R) (c : R) (P : RealConverges f c)=>convergence_after_common_tail f c P I
  have aL t i : 0<ash t i ∧ α (t+J') i≤2*ash t i ∧ ash t i≤2*α (t+J') i := by
    rw [←assoc]
    exact aBox (t+I) i
  have norm t := pair_regular_masked_normalization (α (t+J')) (ash t) (bs t) (bh t) (am _)
    (fun i=>(aL t i).1) (fun i=>(bBox (t+I) i).1) (fun i=>(bBox (t+I) i).2.2)
    (fun i=>(bBox (t+I) i).2.1) (fun i=>(aL t i).2.1) (fun i=>(aL t i).2.2)
  have gp t : 0<g t := mul_pos (wp _) (norm t).1
  have dL i : RealConverges (fun t=>w (t+J')*bh t i/z (t+J') i) (D i) := by
    have X := SI _ _ (DL i)
    simpa only [ash,bs,bh,assoc] using X
  let η := fun t i=>pairRegularSites (ash t) (bs t) i/finSum (pairRegularSites (ash t) (bs t))
  let U := fun t=>coordinates (fun j=>Z (t+J') (pairRegularSites A B j)) (η t)
  let P := fun t=>orthogonalResidual (W (t+J')) (hw (t+J')) (U t)
  have ZE (l : Nat) : pairRegularSites (fun j=>Z l (A j)) (fun j=>Z l (B j))=
      (fun j=>Z l (pairRegularSites A B j)) := by
    funext i
    refine Fin.addCases (motive:=fun i=>pairRegularSites (fun j=>Z l (A j)) (fun j=>Z l (B j)) i=
      Z l (pairRegularSites A B i)) ?_ ?_ i
    · intro i
      change pairRegularSites (fun j=>Z l (A j)) (fun j=>Z l (B j)) (pairRegularA i)=Z l (pairRegularSites A B (pairRegularA i))
      simp only [pairRegular_A]
    · intro i
      change pairRegularSites (fun j=>Z l (A j)) (fun j=>Z l (B j)) (pairRegularB i)=Z l (pairRegularSites A B (pairRegularB i))
      simp only [pairRegular_B]
  have eo t i : dot (E i) (P t)=0 := by
    have H := ort (t+I) i
    change dot (E i) (orthogonalResidual (W (t+I+J)) (hw (t+I+J))
      (coordinates (pairRegularSites (fun j=>Z (t+I+J) (A j)) (fun j=>Z (t+I+J) (B j))) (η t)))=0 at H
    rw [ZE,assoc] at H
    exact H
  have gl j : RealConverges (fun t=>g t*P t j) 0 := by
    simpa only [g,P,U,η,ash,bs,assoc,ZE] using SI _ _ (gL j)
  refine ⟨J',ash,bs,bh,D,aL,(fun t=>bBox (t+I)),(fun t=>b0 (t+I)),(fun t=>bE (t+I)),Dp,dL,
    (fun t=>(norm t).2.2.2.2.2.2.1),(fun t=>(norm t).2.2.2.2.2.2.2.2),eo,gl,?_⟩
  exact eighth_pair_regular_masked_second_route sizes (fun t=>W (t+J')) W0 (fun i j=>SZ _ _ (WL i j)) WI E EI EW
    (fun t=>Z (t+J')) o good A B F ag bg fg inj fa fb S T Si Ti part dis
    (fun t=>s (t+J')) eps g K H Q S0 G frZ (fun t=>sp _) (SZ _ _ sL) ep eL gp ash bs bh (fun t=>b0 (t+I)) (fun t=>bE (t+I))
    v VI vn ve vv f (fun i j=>SZ _ _ (fl i j)) fn fe C (le_of_lt Cp) (fun t=>cov _)
    (fun t=>(norm t).2.2.2.2.2.2.1) (fun t=>(norm t).2.2.2.2.2.2.2.2) eo gl
    (fun i=>SZ _ _ (zL i)) (fun i j=>SZ _ _ (vL i j))
    (fun t i=>by simpa only [ash,bs,bh,mixedOwnerRadius,assoc] using coeff t i)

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
