import AWGNMultistageRegularFullActivation
import AWGNRegularHistoricalGaugeLower
import AWGNMultistageRegularFreeRoom
import AWGNCoveringOwnerFullNormalLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg le_of_lt)

set_option maxHeartbeats 13000000 in
theorem multistage_regular_full_activation_from_lower {m n a h b d k : Nat} (dim : d=n+(h+b))
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WI : CoordinateIndependent W0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (E : Fin h→Fin d→R) (V : Fin b→Fin d→R)
    (EI : CoordinateIndependent (joinVectors E V)) (EW : ∀ i j,dot (W0 i) (joinVectors E V j)=0)
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m)
    (sg : ∀ i,good (Fin.addCases A B i))
    (dist : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) A B))
    (F : Fin k→CentroidBlock m) (f : Fin k→Fin d→R) (fg : ∀ i,good (F i))
    (fd : ∀ i j,F i≠Fin.addCases A B j) (cover : ∀ i,(∀ j,o i≠Fin.addCases A B j)→∃ j,o i=F j)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fW : ∀ i j,dot (W0 i) (f j)=0) (fH : ∀ i j,dot (joinVectors E V i) (f j)=0)
    (s w q g N : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (gp : ∀ t,0<g t)
    (qp : ∀ t,0<q t) (Np : ∀ t,0<N t) (gEq : ∀ t,g t=w t*N t)
    (sL : RealConverges s 0) (qL : RealConverges q 0)
    (sw : RealConverges (fun t=>s t/w t) 0) (sn : RealConverges (fun t=>s t*N t) 0)
    (gap : RealConverges (fun t=>g t/q t) 0)
    (α : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (room : ∀ j i,∃ B:R,0≤B ∧ ∃ T,∀ t,T≤t→realAbs (D t j i/(g t*α t i))≤B)
    (x : Fin d→R) (c L : Fin b→R) (cp : ∀ i,0<c i)
    (anti : x=(fun j=> -(coordinates V c j))) :
    let AA := fun t i=>Z t (A i)
    let BB := fun t i=>Z t (B i)
    let hw := fr.2.2.2.2.2.2.2.1
    let z := fun t i=>compactSiteWeight (fun _ : Fin 1=>BB t i) 0
    let NA := fun t i=>centroidRawProfile (AA t i)
    let _NB := fun t i=>centroidRawProfile (BB t i)
    (∀ i j,RealConverges (fun t=>coordinates (fun l=>orthogonalResidual (W t) (hw t) (AA t l)) (D t i) j) (E i j)) →
    (∀ i j,RealConverges (fun t=>z t i*BB t i j) (V i j)) →
    (∀ i,RealConverges (fun t=>z t i) 0) →
    (∀ j,RealConverges (fun t=>q t*orthogonalResidual (W t) (hw t) (coordinates (AA t) (α t)) j) (x j)) →
    (∀ j,RealConverges (fun t=>q t*z t j*(K-dot (coordinates (AA t) (α t)) (BB t j))) (L j)) →
    (∀ i,RealConverges (fun t=>s t/(g t*α t i)) 0) →
    (∀ i j,i≠j→(NestedPairCoarseGauges s (fun t=>α t i) (fun t=>α t j) (fun t=>NA t i) (fun t=>NA t j)) ∨
      (NestedDirectedSharpGauges s (fun t=>α t i) (fun t=>α t j) (fun t=>K-dot (AA t i) (AA t j)))) →
    (∀ i,(∃ M : Nat→R,(∀ t,0≤M t) ∧ (∀ t,NA t i≤M t*(N t*α t i)) ∧
        RealConverges (fun t=>s t*s t*M t) 0) ∨
      (∃ z' : Nat→R,∃ C : R,0<C ∧ (∀ t,0<z' t) ∧ (∀ t,z' t*NA t i=1) ∧
        RealConverges (fun t=>s t/z' t) 0 ∧ (∀ t,z' t≤C*g t*α t i))) →
    ∃ J T : Nat,∃ θ : Nat→Fin (a+b)→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges (k+1) (fun t=>Fin.cases
        (coordinates (fun i=>Z (t+T+J) (Fin.addCases A B i)) (θ t)) (fun i=>Z (t+T+J) (F i))) := by
  intro AA BB hw z NA NB eL vL zL xL xB oldR oldE oldFree
  let src : Fin (a+b)→CentroidBlock m := Fin.addCases A B
  have ZE t : joinVectors (AA t) (BB t)=(fun i=>Z t (src i)) := by
    funext i
    refine Fin.addCases (motive:=fun i=>joinVectors (AA t) (BB t) i=Z t (src i)) ?_ ?_ i <;> intros <;>
      simp only [joinVectors,Fin.addCases_left,Fin.addCases_right,AA,BB,src]
  have zp t i : 0<z t i := compact_weight_positive _ _
  have zg t i : z t i*NB t i=1 := compact_weight_profile_mass _ _
  have Bg i : good (B i) := by simpa only [Fin.addCases_right] using sg (Fin.natAdd a i)
  have Ag i : good (A i) := by simpa only [Fin.addCases_left] using sg (Fin.castAdd b i)
  have cap t i j : dot (AA t i) (BB t j)≤K := by
    apply fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (Ag i) (Bg j)
    intro xx
    have XX : src (Fin.castAdd b i)=src (Fin.natAdd a j) := by simpa only [src,Fin.addCases_left,Fin.addCases_right] using xx
    have V := congrArg Fin.val (dist XX)
    change i.val=a+j.val at V
    have I := i.isLt
    omega
  have zR i : RealConverges (fun t=>s t/z t i) 0 := by
    have Eq t : s t/z t i=s t*NB t i := by
      have H := zp t i
      have A := AwgnFieldToolkit.div_mul_cancel (a:=s t) (show z t i≠0 by grind only)
      have B := AwgnFieldToolkit.div_mul_cancel (a:=1) (show z t i≠0 by grind only)
      have C := zg t i
      grind only
    simpa only [Eq] using fr.1 _ (Bg i)
  have VN i j : dot (W0 i) (V j)=0 := by
    simpa only [joinVectors,Fin.addCases_right] using EW i (Fin.natAdd h j)
  have vr i := raw_normal_compact_limit_preserved W W0 hw WI WL (fun t=>BB t i) (fun t=>z t i)
    (V i) (fun j=>VN j i) (vL i)
  obtain ⟨J,α',β,box,bp,bL,Nbound,tp,tm,ort,_⟩ := many_atom_prior_physical_reblend W hw E V EI AA BB α D g q z
    gp qp ap am zp eL vr x c cp anti xL gap room
  let Sh := fun (a : Nat→R) (c : R) (P : RealConverges a c)=>convergence_after_common_tail a c P J
  let raw : Nat→Fin (a+b)→R := fun t=>Fin.addCases (α' t) (β t)
  let total := fun t=>finSum (raw t)
  let θ := fun t i=>raw t i/total t
  have Upos t i : 0<raw t i := Fin.addCases (motive:=fun i=>0<raw t i)
    (fun i=>by simpa only [raw,Fin.addCases_left] using (box t i).1) (fun i=>by simpa only [raw,Fin.addCases_right] using bp t i) i
  have pack := multistage_regular_joined_entry_assembly (fun t=>AA (t+J)) (fun t=>BB (t+J))
    (fun t=>α (t+J)) α' β (fun t=>s (t+J)) (fun t=>g (t+J)) (fun t=>q (t+J)) (fun t=>z (t+J))
    (fun t=>NA (t+J)) (fun t=>NB (t+J)) K L c V (fun t=>gp _) (fun t=>qp _) (fun t=>ap _) (fun t=>am _)
    (fun t=>zp _) bp cp (fun t i=>(box t i).2.1) (fun t i=>(box t i).2.2)
    (Sh _ _ gap) (fun t=>cap _) (fun i=>Sh _ _ (xB i)) bL (fun i=>Sh _ _ (oldR i)) (fun i=>Sh _ _ (zL i))
    (fun i=>Sh _ _ (zR i)) (fun i j=>Sh _ _ (vL i j))
    (fun i j ne=>(oldE i j ne).elim
      (fun h=>Or.inl (nested_pair_coarse_common_tail _ _ _ _ _ J h))
      (fun h=>Or.inr (nested_directed_sharp_common_tail _ _ _ _ J h)))
  have massOld := regular_nested_mass_room (fun t=>s (t+J)) (fun t=>w (t+J)) (fun t=>q (t+J)) (fun t=>g (t+J))
    (fun t=>N (t+J)) total β (fun t=>z (t+J)) c (fun t=>sp _) (fun t=>wp _) (fun t=>qp _) (fun t=>Np _)
    (fun t=>le_of_lt (Nbound t).1) (fun t=>zp _) (fun t=>gEq _) (fun t=>(Nbound t).2.2)
    (Sh _ _ sn) (Sh _ _ sw) (Sh _ _ gap) (fun i=>Sh _ _ (zL i)) bL
  have massNew := regular_new_mass_scaled_room (fun t=>s (t+J)) (fun t=>q (t+J)) total β (fun t=>z (t+J)) c
    (fun t=>sp _) (fun t=>qp _) (fun t=>le_of_lt (Nbound t).1) (fun t=>(Nbound t).2.2)
    (Sh _ _ sL) (Sh _ _ qL) (fun t=>zp _) (fun i=>Sh _ _ (zL i)) bL
  have massReg : RealConverges (fun t=>s (t+J)*total t*g (t+J)) 0 := by
    -- N' times g is controlled by the same normalized new mass; here use g=q*(g/q).
    have B := limit_mul _ _ _ _ massNew (Sh _ _ gap)
    have Eq t : (s (t+J)*total t*q (t+J))*(g (t+J)/q (t+J))=s (t+J)*total t*g (t+J) := by
      have C := AwgnFieldToolkit.div_mul_cancel (a:=g (t+J)) (show q (t+J)≠0 by have Q:=qp (t+J);grind only)
      grind only
    simpa only [Eq,AwgnFieldToolkit.zero_mul] using B
  have freed i : RealConverges (fun t=>s (t+J)*s (t+J)*s (t+J)*centroidRawProfile (Z (t+J) (src i))/θ t i) 0 := by
    refine Fin.addCases (motive:=fun i=>RealConverges
      (fun t=>s (t+J)*s (t+J)*s (t+J)*centroidRawProfile (Z (t+J) (src i))/θ t i) 0) ?_ ?_ i
    · intro i
      dsimp only [src,θ,raw]
      simp only [Fin.addCases_left]
      change RealConverges (fun t=>s (t+J)*s (t+J)*s (t+J)*NA (t+J) i/(α' t i/total t)) 0
      rcases oldFree i with ⟨M,M0,maj,sm⟩|⟨r,Rc,Rp,rp,rN,rR,rL⟩
      · apply regular_prior_pair_free_after_reblend (fun t=>s (t+J)) (fun t=>N (t+J)) total
          (fun t=>NA (t+J) i) (fun t=>M (t+J)) (fun t=>α' t i)
          (fun t=>N (t+J)*α (t+J) i) 2 (fun t=>sp _) (fun t=>Np _) (fun t=>(Nbound t).1) (fun t=>(box t i).1)
          (fun _=>centroid_raw_profile_nonneg _) (fun t=>M0 _) (by grind only) (fun t=>maj _) ?_ (Sh _ _ sm) massOld
        intro t
        have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (box t i).2.1 (le_of_lt (Np (t+J)))
        grind only
      · have old := regular_singleton_free_from_gauge_lower (fun t=>s (t+J)) (fun t=>r (t+J))
          (fun t=>g (t+J)) total (fun t=>NA (t+J) i) (fun t=>α (t+J) i) Rc
          (fun t=>sp _) (fun t=>rp _) (fun t=>gp _) (fun t=>(Nbound t).1) (fun t=>ap _ _) Rp
          (fun t=>rN _) (fun t=>rL _) (Sh _ _ rR) massReg
        exact regular_free_room_preserved_by_comparable_weight _ _ _ _ _ (fun t=>sp _)
          (fun _=>centroid_raw_profile_nonneg _) (fun t=>ap _ _) (fun t=>(box t i).1) (fun t=>(Nbound t).1)
          (fun t=>(box t i).2.1) old
    · intro i
      dsimp only [src,θ,raw]
      simp only [Fin.addCases_right]
      change RealConverges (fun t=>s (t+J)*s (t+J)*s (t+J)*NB (t+J) i/(β t i/total t)) 0
      exact regular_calibrated_singleton_free_after_reblend (fun t=>s (t+J)) (fun t=>z (t+J) i)
        (fun t=>q (t+J)) total (fun t=>NB (t+J) i) (fun t=>β t i) (c i)
        (fun t=>zp _ _) (fun t=>qp _) (fun t=>(Nbound t).1) (fun t=>bp t i)
        (fun t=>zg (t+J) i) (Sh _ _ (zR i)) massNew (cp i) (bL i)
  let frameJ := physical_mixed_frame_tail_shift Z W o good s K H Q S G J fr
  have orth t i : dot (joinVectors E V i) (orthogonalResidual (W (t+J)) (hw (t+J))
      (coordinates (fun j=>Z (t+J) (src j)) (θ t)))=0 := by
    rw [←ZE]
    exact ort t i
  have NE (t : Nat) : (Fin.addCases (motive:=fun _=>R) (NA t) (NB t))=(fun i=>centroidRawProfile (Z t (src i))) := by
    funext i
    refine Fin.addCases (motive:=fun i=>Fin.addCases (motive:=fun _=>R) (NA t) (NB t) i=
      centroidRawProfile (Z t (src i))) ?_ ?_ i <;> intros <;>
      simp only [Fin.addCases_left,Fin.addCases_right,src,NA,NB,AA,BB]
  obtain ⟨T,ed⟩ := regular_reblend_terminal_raw_edge_endpoint dim (fun t=>W (t+J)) W0 WI (fun i j=>Sh _ _ (WL i j))
    (joinVectors E V) EI EW (fun t=>Z (t+J)) o good src sg (fun i j ne e=>ne (dist e)) F f fg fd cover
    (fun i j=>Sh _ _ (fl i j)) fW fH (fun t=>s (t+J)) K H Q S G frameJ raw θ total K0
    (fun t=>sp _) (fun t=>(Nbound t).1) (Sh _ _ sL) Upos tp tm (fun _ _=>rfl) orth
    (fun i j ne=>by simpa only [ZE,NE,raw] using pack i j ne) freed
  exact ⟨J,T,(fun t=>θ (t+T)),(fun t=>tp _),(fun t=>tm _),ed⟩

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
