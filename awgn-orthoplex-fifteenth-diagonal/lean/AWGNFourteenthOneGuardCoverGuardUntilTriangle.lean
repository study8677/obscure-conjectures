import AWGNFourteenthTwoGuardHistoriesCoverOpposed
import AWGNAlignedHistoricalOpposedRetainedCoverSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_cover_guard_until_triangle {m n f h : Nat}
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
         (∀ a,g a=0) ∧
         (∃ c : Fin 3→R,(∀ i,0<c i) ∧ coordinates C c=(fun _=>0) ∧ CoordinateIndependent (fun i : Fin 2=>C i.succ)) ∧
         (∀ a b,dot (C a) (y b)=0)) := by
  intro E D T U Q qg ek
  rcases B.one_guard_cover_guard_until_mixed i j k ij ik jk d l dl P K0 sp y yl z L jdis σ ss X
    iz r rp initial jz u up second rank kd qg ek with done|rest
  · exact Or.inl done
  let ρ := fun t=>L.stage.σ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences L.stage.σ σ L.stage.ss ss
  let ps := P.rebase ρ rs
  let act := L.stage.exactSample σ ss
  obtain ⟨H,δ,ds,PA,PB,er,ew,am,vi,vw,eo,eu,du,vy,va,vb,vk,route⟩ := rest
  let Lt := act.along H.stage.σ H.stage.ss
  have time t : H.stage.σ t=Lt.σ t := rfl
  let Rt := H.stage.withExactScheduleSix Lt.σ time
  have revTime t : Lt.σ t=Rt.σ t := rfl
  let XA : HistoricalCompactOn (Lt.withExactScheduleSix Rt.σ revTime) ps.W0 ω v δ :=
    ⟨PA.weight,PA.val,PA.block,PA.limW,PA.limV,PA.global,PA.mass,PA.orthW,PA.orthE,PA.polar⟩
  let zs := fun t=>Z (ρ t)
  let Ss := fun t=>s (ρ t)
  have spp t : 0<Ss t := sp (ρ t)
  have yL a b : RealConverges (fun t=>zs t (B.F a) b) (y a b) :=
    limit_along_strict_steps _ _ (yl a b) ρ rs
  let V := joinVectors (joinVectors E D) U
  let ei (a : Fin (B.k i+1)) := Fin.castAdd (B.k k) (Fin.castAdd (B.k j+1) a)
  let di (a : Fin (B.k j+1)) := Fin.castAdd (B.k k) (Fin.natAdd (B.k i+1) a)
  have eV a : V (ei a)=E a := by simp only [V,ei,joinVectors,Fin.addCases_left]
  have dV a : V (di a)=D a := by simp only [V,di,joinVectors,Fin.addCases_left,Fin.addCases_right]
  have eqP a : dot (E a) (ps.cov k).pk.val=0 := by
    have h := vk (ei a)
    change dot (V (ei a)) (ps.cov k).pk.val=0 at h
    rwa [eV] at h
  have dqP a : dot (D a) (ps.cov k).pk.val=0 := by
    have h := vk (di a)
    change dot (V (di a)) (ps.cov k).pk.val=0 at h
    rwa [dV] at h
  have ex a : dot (E a) PB.val=0 := by
    have h := vb (ei a)
    change dot (V (ei a)) PB.val=0 at h
    rwa [eV] at h
  have dx a : dot (D a) XA.val=0 := by
    have h := va (di a)
    change dot (V (di a)) XA.val=0 at h
    rwa [dV] at h
  rcases route with ha|hb|tri
  · obtain ⟨az,kz,w,wp,opp,co,fy⟩ := ha
    have bal : PA.val=(fun a=> -(w*(ps.cov k).pk.val a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (opp a))
    have win := B.two_guard_histories_cover_opposed i j k d l ps K0 spp y yL Lt H.stage time δ ds PA PB
      L.mem H.mem L.inj H.inj (fun a b=>Ne.symm (am b a)) kd H.jdis L.fdis H.fdis jz u up second
      az kz w wp bal (by omega) L.pInd H.pInd eo eu du L.pW H.pW eqP dqP ex (co 1 (by decide) (by decide)).2
      L.pY H.pY (fun a=>(fy a).2)
    cases win with
    | inl w =>
      obtain ⟨w⟩ := w
      exact Or.inl (Or.inr (Or.inl ⟨w.unbase ρ rs⟩))
    | inr w => exact Or.inl (Or.inr (Or.inr (w.unbase rs)))
  · obtain ⟨bz,kz,w,wp,opp,co,fy⟩ := hb
    have bal : PB.val=(fun a=> -(w*(ps.cov k).pk.val a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (opp a))
    have win := B.two_guard_histories_cover_opposed j i k l d ps K0 spp y yL Rt Lt revTime δ ds PB XA
      H.mem L.mem H.inj L.inj am H.jdis kd H.fdis L.fdis iz r rp initial
      bz kz w wp bal (by omega) H.pInd L.pInd (fun a b=>(dot_comm _ _).trans (eo b a)) du eu H.pW L.pW dqP eqP dx
      (co 0 (by decide) (by decide)).2 H.pY L.pY (fun a=>(fy a).2)
    cases win with
    | inl w =>
      obtain ⟨w⟩ := w
      exact Or.inl (Or.inr (Or.inl ⟨w.unbase ρ rs⟩))
    | inr w => exact Or.inl (Or.inr (Or.inr (w.unbase rs)))
  · exact Or.inr ⟨H,δ,ds,PA,PB,er,ew,am,vi,vw,eo,eu,du,vy,va,vb,vk,tri⟩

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
