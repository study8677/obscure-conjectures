import AWGNMultistageRegularEntryAssembly

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)

theorem nested_pair_coarse_common_tail (s u v A B : Nat→R) (J : Nat)
    (old : NestedPairCoarseGauges s u v A B) :
    NestedPairCoarseGauges (fun t=>s (t+J)) (fun t=>u (t+J)) (fun t=>v (t+J))
      (fun t=>A (t+J)) (fun t=>B (t+J)) := by
  obtain ⟨⟨l,a,b,L,P,lp,ap,bp,L0,lo,hi,maj,bnd,sm⟩⟩ := old
  exact ⟨⟨(fun t=>l (t+J)),(fun t=>a (t+J)),(fun t=>b (t+J)),(fun t=>L (t+J)),(fun t=>P (t+J)),
    (fun t=>lp _),(fun t=>ap _),(fun t=>bp _),(fun t=>L0 _),(fun t=>lo _),(fun t=>hi _),(fun t=>maj _),
    (fun t=>bnd _),convergence_after_common_tail _ _ sm J⟩⟩

theorem nested_directed_sharp_common_tail (s u v D : Nat→R) (J : Nat)
    (old : NestedDirectedSharpGauges s u v D) :
    NestedDirectedSharpGauges (fun t=>s (t+J)) (fun t=>u (t+J)) (fun t=>v (t+J)) (fun t=>D (t+J)) := by
  obtain ⟨⟨g,h,e,L,H,C,gp,hp,ep,Lp,H0,C0,lo,hi,bd,room⟩⟩ := old
  exact ⟨⟨(fun t=>g (t+J)),(fun t=>h (t+J)),(fun t=>e (t+J)),L,H,C,(fun t=>gp _),(fun t=>hp _),
    (fun t=>ep _),Lp,H0,C0,(fun t=>lo _),(fun t=>hi _),(fun t=>bd _),
    convergence_after_common_tail _ _ room J⟩⟩

set_option maxHeartbeats 6200000 in
theorem regular_reblend_terminal_raw_edge_endpoint {m n d a h k : Nat}
    (dim : d=n+h)
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WI : CoordinateIndependent W0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Head : Fin h→Fin d→R) (HI : CoordinateIndependent Head) (cross : ∀ i j,dot (W0 i) (Head j)=0)
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (Ssrc : Fin a→CentroidBlock m) (sg : ∀ i,good (Ssrc i)) (dist : ∀ i j,i≠j→Ssrc i≠Ssrc j)
    (F : Fin k→CentroidBlock m) (f : Fin k→Fin d→R) (fg : ∀ i,good (F i))
    (fd : ∀ i j,F i≠Ssrc j) (cover : ∀ i,(∀ j,o i≠Ssrc j)→∃ j,o i=F j)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fW : ∀ i j,dot (W0 i) (f j)=0) (fH : ∀ i j,dot (Head i) (f j)=0)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (u θ : Nat→Fin a→R) (L : Nat→R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (Lp : ∀ t,0<L t) (sL : RealConverges s 0) (up : ∀ t i,0<u t i) (tp : ∀ t i,0<θ t i)
    (mass : ∀ t,finSum (θ t)=1) (tDef : ∀ t i,θ t i=u t i/L t) :
    let X := fun t i=>Z t (Ssrc i)
    let N := fun t i=>centroidRawProfile (X t i)
    let hW := fr.2.2.2.2.2.2.2.1
    let U := fun t=>coordinates (X t) (θ t)
    (∀ t i,dot (Head i) (orthogonalResidual (W t) (hW t) (U t))=0) →
    (∀ i j,i≠j→(NestedPairCoarseGauges s (fun t=>u t i) (fun t=>u t j) (fun t=>N t i) (fun t=>N t j)) ∨
      (NestedDirectedSharpGauges s (fun t=>u t i) (fun t=>u t j) (fun t=>K-dot (X t i) (X t j)))) →
    (∀ i,RealConverges (fun t=>s t*s t*s t*N t i/θ t i) 0) →
    ∃ J : Nat, HasTargetDotEdges (k+1) (fun t=>Fin.cases (U (t+J)) (fun i=>Z (t+J) (F i))) := by
  intro X N hW U ort pack free
  obtain ⟨J,zero⟩ := reblend_full_head_terminal_zero dim W W0 hW Head HI WI cross WL U ort
  let Sh := fun (a : Nat→R) (c : R) (P : RealConverges a c)=>convergence_after_common_tail a c P J
  have frJ := physical_mixed_frame_tail_shift Z W o good s K H Q S G J fr
  have fZ j := reblend_full_head_finite_zero dim W0 Head HI WI cross (f j) (fun i=>fW i j) (fun i=>fH i j)
  have score := multistage_regular_raw_scores_from_physical_frame
    (fun t=>W (t+J)) W0 (fun i j=>Sh _ _ (WL i j)) (fun t=>Z (t+J)) o good Ssrc sg dist F f fg fd cover
    (fun i j=>Sh _ _ (fl i j)) (fun t=>s (t+J)) K H Q S G frJ
    (fun t=>u (t+J)) (fun t=>θ (t+J)) (fun t=>L (t+J)) K0
    (fun t=>sp _) (fun t=>Lp _) (Sh _ _ sL) (fun t=>up _) (fun t=>tp _) (fun t=>mass _) (fun t=>tDef _)
    (fun i j ne=>(pack i j ne).elim
      (fun h=>Or.inl (nested_pair_coarse_common_tail _ _ _ _ _ J h))
      (fun h=>Or.inr (nested_directed_sharp_common_tail _ _ _ _ J h)))
    (fun i=>Sh _ _ (free i)) zero
  exact ⟨J,regular_terminal_score_target_edges (fun t=>U (t+J)) (fun t i=>Z (t+J) (F i))
    (fun i j=>by simpa only [fZ i j] using Sh _ _ (fl i j)) score⟩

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
