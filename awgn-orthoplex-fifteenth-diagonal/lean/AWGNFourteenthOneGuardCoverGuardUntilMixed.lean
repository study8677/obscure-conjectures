import AWGNFourteenthOneGuardCoverGuardAlign
import AWGNAlignedHistoricalOpposedRetainedCoverSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_cover_guard_until_mixed {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k) (d l : Fin B.b) (dl : d≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (z : Fin B.q) (L : LowOneGuardInitialActivationSevenResidual B i z d P y)
    (jdis : ∀ u a,B.A j u≠B.activatesOneSites i d a)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (r : R) (rp : 0<r)
    (initial : (P.cov i).pk.val=(fun a=> -(r*v (B.D d) a)))
    (jz : (P.cov j).pk.weight=0) (u : R) (up : 0<u)
    (second : (P.cov j).pk.val=(fun a=> -(u*v (B.D l) a)))
    (rank : (B.k i+1+(B.k j+1))+B.k k=5)
    (kd : ∀ u a,B.A k u≠B.activatesOneSites i d a) :
    let E := B.activatesOneProbes i d
    let D := B.activatesOneProbes j l
    let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
    let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
    let Q := joinVectors E (joinVectors T U)
    (∀ a,dot (Q a) (v (B.D l))=0) →
    (∀ a,dot (E a) (P.cov k).pk.val=0) →
    (Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
      Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1)) ∨
    (let ρ := fun t=>L.stage.σ (σ t)
     let rs := strict_steps_compose_sequences L.stage.σ σ L.stage.ss ss
     let ps := P.rebase ρ rs
     let act := L.stage.exactSample σ ss
     ∃ (H : LowOneGuardInitialActivationSevenResidual B j k l ps y) (δ : Nat→Nat) (_ds : StrictSteps δ),
       let Lt := act.along H.stage.σ H.stage.ss
       let time (t : Nat) : H.stage.σ t=Lt.σ t := rfl
       ∃ (PA : HistoricalCompactOn Lt ps.W0 ω v δ)
         (PB : HistoricalCompactOn (H.stage.withExactScheduleSix Lt.σ time) ps.W0 ω v δ),
         PA.val=X.val ∧ PA.weight=X.weight ∧
         (∀ a b,B.activatesOneSites i d a≠B.activatesOneSites j l b) ∧
         let V := joinVectors (joinVectors E D) U
         CoordinateIndependent V ∧ (∀ a b,dot (ps.W0 a) (V b)=0) ∧
         (∀ a b,dot (E a) (D b)=0) ∧ (∀ a b,dot (E a) (U b)=0) ∧
         (∀ a b,dot (D a) (U b)=0) ∧
         (∀ a b,dot (V a) (y b)=0) ∧ (∀ a,dot (V a) PA.val=0) ∧
         (∀ a,dot (V a) PB.val=0) ∧ (∀ a,dot (V a) (ps.cov k).pk.val=0) ∧
         let C : Fin 3→Fin (n+7)→R := Fin.cases PA.val (Fin.cases PB.val (fun _ : Fin 1=>(ps.cov k).pk.val))
         let g : Fin 3→R := Fin.cases PA.weight (Fin.cases PB.weight (fun _ : Fin 1=>(ps.cov k).pk.weight))
         ((g 0=0 ∧ g 2=0 ∧ ∃ r:R,0<r ∧ (∀ a,C 0 a+r*C 2 a=0) ∧
            (∀ q : Fin 3,q≠0→q≠2→dot (C 0) (C q)=0 ∧ dot (C 2) (C q)=0) ∧
            (∀ a,dot (C 0) (y a)=0 ∧ dot (C 2) (y a)=0)) ∨
          (g 1=0 ∧ g 2=0 ∧ ∃ r:R,0<r ∧ (∀ a,C 1 a+r*C 2 a=0) ∧
            (∀ q : Fin 3,q≠1→q≠2→dot (C 1) (C q)=0 ∧ dot (C 2) (C q)=0) ∧
            (∀ a,dot (C 1) (y a)=0 ∧ dot (C 2) (y a)=0)) ∨
          ((∀ a,g a=0) ∧ (∃ c : Fin 3→R,(∀ i,0<c i) ∧ coordinates C c=(fun _=>0) ∧ CoordinateIndependent (fun i : Fin 2=>C i.succ)) ∧
            (∀ a b,dot (C a) (y b)=0)))) := by
  intro E D T U Q qg ek
  classical
  let ρ := fun t=>L.stage.σ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences L.stage.σ σ L.stage.ss ss
  let ps := P.rebase ρ rs
  let act := L.stage.exactSample σ ss
  let zs := fun t=>Z (ρ t)
  let Ss := fun t=>s (ρ t)
  have spp t : 0<Ss t := sp (ρ t)
  have yL a b : RealConverges (fun t=>zs t (B.F a) b) (y a b) := limit_along_strict_steps _ _ (yl a b) ρ rs
  obtain ⟨H,δ,ds,Y,es,xl,xe,xw,ey,dx⟩ := B.one_guard_cover_guard_align i j k ij jk d l dl P K0 sp y yl
    z L jdis σ ss X iz r rp initial jz u up second
  let Lt := act.along H.stage.σ H.stage.ss
  have time t : H.stage.σ t=Lt.σ t := rfl
  let PA : HistoricalCompactOn Lt ps.W0 ω v δ :=
    ⟨xl.weight,xl.val,xl.block,xl.limW,xl.limV,xl.global,xl.mass,xl.orthW,xl.orthE,xl.polar⟩
  let PB : HistoricalCompactOn (H.stage.withExactScheduleSix Lt.σ time) ps.W0 ω v δ :=
    ⟨Y.weight,Y.val,Y.block,Y.limW,Y.limV,Y.global,Y.mass,Y.orthW,Y.orthE,Y.polar⟩
  let A := B.activatesOneSites i d
  let M := B.activatesOneSites j l
  have am a b : A a≠M b := by
    refine Fin.addCases (motive:=fun a=>A a≠M b) ?_ ?_ a
    · intro a
      simpa only [A,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using
        (Fin.addCases (motive:=fun b=>B.A i a≠M b)
          (fun b=>by simpa only [M,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.dis i j ij a b)
          (fun _=>by simpa only [M,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using Ne.symm (B.da l i a)) b)
    · intro a
      simpa only [A,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using
        (Fin.addCases (motive:=fun b=>B.D d≠M b)
          (fun b=>by simpa only [M,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.da d j b)
          (fun _=>by simpa only [M,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using fun e=>dl (B.di e)) b)
  let J := joinVectors E D
  let V := joinVectors J U
  have eo a b : dot (E a) (D b)=0 := by
    exact Fin.addCases (motive:=fun b=>dot (E a) (D b)=0)
      (fun b=>by simpa only [D,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using
        (Fin.addCases (motive:=fun a=>dot (E a) (v (B.A j b.succ))=0)
          (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ao i j ij a.succ b.succ)
          (fun _=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using
            (dot_comm _ _).trans (B.ed j b.succ d)) a))
      (fun _=>by
        have q := qg (Fin.castAdd (B.k j+B.k k) a)
        change dot (joinVectors E (joinVectors T U) (Fin.castAdd (B.k j+B.k k) a)) (v (B.D l))=0 at q
        simpa only [D,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left,Fin.addCases_right] using q) b
  have eu a b : dot (E a) (U b)=0 :=
    Fin.addCases (motive:=fun a=>dot (E a) (U b)=0)
      (fun a=>by simpa only [E,U,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ao i k ik a.succ b.succ)
      (fun _=>by simpa only [E,U,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using
        (dot_comm _ _).trans (B.ed k b.succ d)) a
  have W i a : dot (ps.W0 i) (U a)=0 := by
    let g := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
    exact g.2.1 _ (B.am k a.succ) _ _ (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am k a.succ)) i
  have geo := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k k)=>⟨k,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have uy a b : dot (U a) (y b)=0 := by
    simpa only [U,Fin.addCases_right] using geo.2.1 a (Fin.natAdd B.q b)
  have uk a : dot (U a) (ps.cov k).pk.val=0 := by
    change dot (U a) (P.cov k).pk.val=0
    simpa only [U,Fin.addCases_left] using geo.2.1 a (Fin.castAdd f k)
  have xk a : dot (U a) PA.val=0 :=
    PA.orthogonalPositiveCore (B.A k) (B.am k) (B.az k) kd (B.l k) (B.lp k) (B.lz k) a.succ
  have yk a : dot (U a) PB.val=0 :=
    PB.orthogonalPositiveCore (B.A k) (B.am k) (B.az k) H.jdis (B.l k) (B.lp k) (B.lz k) a.succ
  have dj a : dot (D a) PA.val=0 := by change dot (D a) xl.val=0;rw [xe];exact dx a
  have combine x (ex : ∀ a,dot (E a) x=0) (gx : ∀ a,dot (D a) x=0) (ux : ∀ a,dot (U a) x=0) a :
      dot (V a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (V a) x=0)
      (fun a=>Fin.addCases (motive:=fun a=>dot (V (Fin.castAdd (B.k k) a)) x=0)
        (fun a=>by simpa only [V,J,joinVectors,Fin.addCases_left] using ex a)
        (fun a=>by simpa only [V,J,joinVectors,Fin.addCases_left,Fin.addCases_right] using gx a) a)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_right] using ux a) a
  have vi : CoordinateIndependent V := AwgnFieldProjection.independent_orthogonal_join _ _
    (AwgnFieldProjection.independent_orthogonal_join _ _ L.pInd H.pInd eo) (B.tail_independent k)
    (fun a b=>Fin.addCases (motive:=fun a=>dot (J a) (U b)=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using eu a b)
      (fun a=>by simpa only [J,U,joinVectors,Fin.addCases_right] using H.pTail a b.succ) a)
  have vw a b : dot (ps.W0 a) (V b)=0 :=
    (dot_comm _ _).trans (combine (ps.W0 a) (fun b=>(dot_comm _ _).trans (L.pW a b))
      (fun b=>(dot_comm _ _).trans (H.pW a b)) (fun b=>(dot_comm _ _).trans (W a b)) b)
  have vy a b : dot (V a) (y b)=0 := combine _ (fun a=>L.pY a b) (fun a=>H.pY a b) (fun a=>uy a b) a
  have va a : dot (V a) PA.val=0 := combine _ PA.orthE dj xk a
  have vb a : dot (V a) PB.val=0 := combine _ ey PB.orthE yk a
  have vk a : dot (V a) (ps.cov k).pk.val=0 := combine _ ek H.pJ uk a
  let N0 := joinVectors ps.W0 V
  have phys := physical_mixed_frame_limit_geometry ps.W ps.W0 ps.WL zs ps.o (fun D=>D∈base) Ss K ps.H ps.Q ps.S ps.G ps.frame
  have NN : CoordinateIndependent N0 := AwgnFieldProjection.independent_orthogonal_join _ _ phys.1 vi vw
  have len : n+5=n+((B.k i+1+(B.k j+1))+B.k k) := by omega
  let N := fun a : Fin (n+5)=>N0 (Fin.cast len a)
  have Ni : CoordinateIndependent N := independent_rows_cast len N0 NN
  have norm x (xw : ∀ a,dot (ps.W0 a) x=0) (xv : ∀ a,dot (V a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (N0 a) x=0)
      (fun a=>by simpa only [N0,joinVectors,Fin.addCases_left] using xw a)
      (fun a=>by simpa only [N0,joinVectors,Fin.addCases_right] using xv a) (Fin.cast len a)
  rcases aligned_two_histories_one_cover_plane Lt H.stage time δ ds PA PB (ps.cov k).pk L.mem H.mem (B.am k)
    am (fun a b=>Ne.symm (kd b a)) (fun a b=>Ne.symm (H.jdis b a)) spp
    B.F B.fm B.fi L.fdis H.fdis (fun a b=>B.fa a k b) y yL N Ni (norm _ PA.orthW va)
    (norm _ PB.orthW vb) (norm _ (ps.cov k).pk.Wval vk)
    (fun a b=>norm _ (fun a'=>phys.2.2 _ (B.fm a) _ (yL a) a') (fun b=>vy b a) b) with w|circ
  · obtain ⟨w⟩ := w
    exact Or.inl (Or.inl ⟨w.unbase rs⟩)
  · have er : PA.val=X.val := xe
    have ew : PA.weight=X.weight := xw
    rcases circ with pairs|tri
    · rcases three_plane_opposed_exterior_orient pairs with hh|ha|hb
      · obtain ⟨az,bz,r0,rp0,op,co,fy⟩ := hh
        have eq0 : PA.val=(fun a=> -(r0*PB.val a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (op a))
        have win := aligned_historical_opposed_retained_cover_seven Lt H.stage time δ ds PA PB 0 L.mem H.mem L.inj H.inj am
          (B.A k) (B.am k) (B.ai k) kd H.jdis (B.az k) (B.l k) (B.lp k) (B.lz k) (ps.cov k).pk
          (fun z=>(ps.cov k).centered ps.WL ps.frame (B.am k) z (B.lp k) (B.lm k) (B.lz k) (fun a u=>ps.iv _ (B.am k a) u))
          B.F B.fm B.fi L.fdis H.fdis (fun a b=>B.fa a k b) y yL spp K0 ps.WL ps.iw ps.iv r0 rp0 az bz eq0 rank
          vi vw vb vk vy (co 2 (by decide) (by decide)).2 (fun a=>(fy a).2)
        cases win with
        | inl w =>
          obtain ⟨w⟩ := w
          exact Or.inl (Or.inr (Or.inl ⟨w.unbase ρ rs⟩))
        | inr w => exact Or.inl (Or.inr (Or.inr (w.unbase rs)))
      · exact Or.inr ⟨H,δ,ds,PA,PB,er,ew,am,vi,vw,eo,eu,(fun a b=>H.pTail a b.succ),vy,va,vb,vk,Or.inl ha⟩
      · exact Or.inr ⟨H,δ,ds,PA,PB,er,ew,am,vi,vw,eo,eu,(fun a b=>H.pTail a b.succ),vy,va,vb,vk,Or.inr (Or.inl hb)⟩
    · exact Or.inr ⟨H,δ,ds,PA,PB,er,ew,am,vi,vw,eo,eu,(fun a b=>H.pTail a b.succ),vy,va,vb,vk,Or.inr (Or.inr tri)⟩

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
