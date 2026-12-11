import AWGNTenthOneFreeFinalGeometry
import AWGNTenthOneFreeHistoryAbsorb

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18500000 in
theorem TwoPairsThreeRegularDivergentPacket.last_free_guard_terminal_preparation {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : TwoPairsThreeRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TwoPairsThreeRegularDivergentPacket base ω v L F y Z s K)
    (sp : ∀ t,0<s t) (r q : Fin 2) (rq : r≠q) (zq : (P.pk q).weight=0)
    (H : ThreeGuardPreparedMacro P r)
    (i j l : Fin 3) (ij : i≠j) (il : i≠l) (jl : j≠l)
    (hi : ∃ k,H.pick k=i) (hj : ∀ k,H.pick k≠j)
    (co : R) (cp : 0<co) (eq : ∀ t,(P.pk q).val t= -(co*v (L.D j) t))
    (ρ : Nat→Nat) (rs : StrictSteps ρ)
    (θ : Nat→Fin (H.a+1)→R) (tp : ∀ t i,0<θ t i) (tm : ∀ t,finSum (θ t)=1) :
    let A : Fin (H.a+1)→CentroidBlock m := Fin.addCases (m:=H.a) (n:=1) H.A (fun _=>L.D l)
    let E := joinVectors H.E (fun _ : Fin 1=>v (L.D l))
    (∀ i j,RealConverges (fun t=>s (ρ t)*s (ρ t)*zeroSelfDeficit (fun k=>Z (ρ t) (A k)) K i j*θ t j/θ t i) 0) →
    (∀ t i,dot (E i) (orthogonalResidual (P.W (ρ t)) (P.frame.2.2.2.2.2.2.2.1 (ρ t))
      (coordinates (fun j=>Z (ρ t) (A j)) (θ t)))=0) →
    (∀ i,L.D l≠H.A i) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      Nonempty (ZeroMergedBlockCrossPacket (fun t=>P.W (ρ (σ t))) (fun t=>Z (ρ (σ t))) P.o
        (fun D=>D∈base) (fun t=>s (ρ (σ t))) K P.Sa A (fun t=>θ (σ t))) := by
  intro A E rate probe dl
  let Pρ := P.along ρ rs
  let good := fun D=>D∈base
  have ag k : good (A k) := Fin.addCases (motive:=fun k=>good (A k))
    (fun k=>by simpa only [A,Fin.addCases_left] using H.ag k)
    (fun _=>by simpa only [A,Fin.addCases_right] using L.dm l) k
  have ai : Function.Injective A := fin_join_injective_disjoint H.A (fun _ : Fin 1=>L.D l) H.ai
    (fun _ _ _=>Subsingleton.elim _ _) (fun u _=>Ne.symm (dl u))
  have out D (dh : ∀ k,D≠H.A k) (dd : D≠L.D l) : ∀ k,D≠A k := Fin.addCases (motive:=fun k=>D≠A k)
    (fun k=>by simpa only [A,Fin.addCases_left] using dh k)
    (fun _=>by simpa only [A,Fin.addCases_right] using dd)
  have bA k : ∀ u,L.A q k≠A u := out _ (H.dis _ (L.aa q r (Ne.symm rq) k)
    (fun k'=>Ne.symm (L.ad (H.pick k') q k))) (Ne.symm (L.ad l q k))
  obtain ⟨k,p,loc,po,pi,cover,_,hp⟩ :=
    selected_union_owner_frame Pρ.W Pρ.frame.2.2.2.2.2.2.2.1 P.o A (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  let pc := simplex_covering_from_opposite_pair_five (Pρ.pk q) (P.c q) (P.op q)
  obtain ⟨σ,ss,Ω,x,wL,xL,_,xM,xW,xE,pol,guard,B,prEq⟩ :=
    compact_merge_against_external_guard_five Pρ.W P.W0 Pρ.WL (fun t=>Z (ρ t)) P.o good
      (fun t=>s (ρ t)) K P.H P.Q P.Sa P.Ga (fun t=>sp (ρ t)) Pρ.frame
      A ag (fun _ _ h=>ai h) p loc pi po cover hp θ tp tm rate E (L.A q) (L.am q) bA v ω pc zq
      probe Pρ.iw Pρ.iv
  have pJ := pol _ (L.dm j) (out _ (H.dis _ (L.ad j r) (fun u e=>hj u (L.di e).symm))
    (fun e=>jl (L.di e))) (L.dz j)
  have x0 := P.last_free_guard_final_limit_zero r q rq H i j l ij il jl hi co cp eq x xW xE
    (fun u=>pol _ (L.am q u) (bA u) (L.az q u)) pJ guard
  have Ω1 : Ω=1 := by
    rw [x0] at xM
    have Z : coordSize (fun _ : Fin (n+5)=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
    rwa [Z,AwgnFieldToolkit.add_zero] at xM
  have zero j : RealConverges (fun t=>orthogonalResidual (fun i=>P.W (ρ (σ t)) (B.p i)) (B.hp t)
      (coordinates (fun i=>Z (ρ (σ t)) (A i)) (θ (σ t))) j) 0 := by
    have Q : RealConverges _ 1 := Ω1 ▸ wL
    have J := xL j
    rw [congrFun x0 j] at J
    have M := recovery_limit_when_weight_positive _ _ _ _ (show (0:R)<1 by grind only) Q J
    have goalEq : (fun t=>orthogonalResidual (fun i=>P.W (ρ (σ t)) (B.p i)) (B.hp t)
      (coordinates (fun i=>Z (ρ (σ t)) (A i)) (θ (σ t))) j) = _ :=
      funext (fun t=>congrFun (prEq t) j)
    rw [goalEq]
    simpa only [show (0:R)/1=0 by grind only] using M
  exact ⟨σ,ss,⟨B.toZero zero⟩⟩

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
