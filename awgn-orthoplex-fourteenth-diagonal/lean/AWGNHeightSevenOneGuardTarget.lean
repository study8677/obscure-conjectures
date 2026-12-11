import AWGNHeightSevenOneGuardProbeSpan
import AWGNTwoHeterogeneousZeroTarget
import AWGNPhysicalGeneralSimplexCovering
import AWGNSimplexRegularFirstHistoryFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 22000000 in
theorem one_guard_divergent_simplex_target {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {rk : Fin 2→Nat} {hr : rk 0+rk 1=4}
    (L : HeightSevenOneGuardLabels base ω v rk hr)
    (W : Nat→Fin n→Fin (n+5)→R) (W0 : Fin n→Fin (n+5)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+5)→R) (o : Fin n→CentroidBlock m)
    (s : Nat→R) (K H Q Sa Ga : R) (sp : ∀ t,0<s t) (K0 : 0≤K)
    (fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q Sa Ga)
    (pk : ∀ i,SimplexCompactCovering W W0 Z o (fun D=>D∈base) (L.A i) s K Sa v id)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (F : Fin f→CentroidBlock m) (y : Fin f→Fin (n+5)→R)
    (fg : ∀ i,F i∈base) (fa : ∀ i j k,F i≠L.A j k) (df : ∀ a i,L.D a≠F i)
    (yf : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (r : Fin 2) (rz : (pk r).weight=0)
    (RA : CenteredSimplexPhysicalRates W W0 Z o (fun D=>D∈base) (L.A r) s K H Q Sa Ga fr v (pk r))
    (c : Fin 1→R) (cp : ∃ i,0<c i)
    (rep : (pk r).val=(fun j=> -(coordinates (fun i=>v (L.D i)) c j)))
    (b : Fin (2+f)→Fin 1→R)
    (be : ∀ j,(Fin.addCases (fun i=>(pk i).val) y : Fin (2+f)→Fin (n+5)→R) j =
        (fun l=> -(coordinates (fun i=>v (L.D i)) (b j) l)))
    (perp : ∀ a,0<c a→∀ j,r≠j→dot (v (L.D a)) (pk j).val=0)
    (perpF : ∀ a,0<c a→∀ j,dot (v (L.D a)) (y j)=0) :
    Nonempty (TwoMacroTargetWitness base Z F) := by
  let q := other_polar_label r
  have rq : r≠q := Ne.symm (other_polar_label_ne r)
  let V := fun i=>v (L.D i)
  let E := fun j : Fin (rk r)=>v (L.A r j.succ)
  let E' := joinVectors E V
  let A : Fin ((rk r+1)+1)→CentroidBlock m := Fin.addCases (L.A r) L.D
  have all i : 0<c i := by
    obtain ⟨k,h⟩ := cp
    rw [Subsingleton.elim i k]
    exact h
  have Ai : Function.Injective A := fin_join_injective_disjoint (L.A r) L.D (L.ai r)
    (fun _ _ _=>Subsingleton.elim _ _) (fun i j=>Ne.symm (L.ad j r i))
  have ag i : A i∈base := Fin.addCases (motive:=fun i=>A i∈base)
    (fun i=>by simpa only [A,Fin.addCases_left] using L.am r i)
    (fun i=>by simpa only [A,Fin.addCases_right] using L.dm i) i
  have out X (xa : ∀ i,X≠L.A r i) (xd : ∀ i,X≠L.D i) : ∀ i,X≠A i := Fin.addCases (motive:=fun i=>X≠A i)
    (fun i=>by simpa only [A,Fin.addCases_left] using xa i) (fun i=>by simpa only [A,Fin.addCases_right] using xd i)
  have ba i : ∀ j,L.A q i≠A j := out _ (L.aa q r (Ne.symm rq) i) (fun j=>Ne.symm (L.ad j q i))
  have fA i : ∀ j,F i≠A j := out _ (fa i r) (fun j=>Ne.symm (df j i))
  have fB i : ∀ j,F i≠L.A q j := fa i q
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o (fun D=>D∈base) s K H Q Sa Ga fr
  have nm D (dg : D∈base) i : dot (W0 i) (v D)=0 :=
    geom.2.1 _ dg _ _ (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (iv _ dg) i
  have EI : CoordinateIndependent E' := AwgnFieldProjection.independent_orthogonal_join E V (L.eOwn r) L.dd
    (fun i j=>L.eo r i.succ j)
  have EW i j : dot (W0 i) (E' j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (E' j)=0)
    (fun k=>by simpa only [E',joinVectors,Fin.addCases_left] using nm _ (L.am r k.succ) i)
    (fun j=>by simpa only [E',joinVectors,Fin.addCases_right] using nm _ (L.dm j) i) j
  obtain ⟨act⟩ := physical_simplex_first_regular_activation W W0 geom.1 WL Z o (fun D=>D∈base)
    s K H Q Sa Ga fr K0 sp (L.A r) L.D (L.am r) L.dm Ai v (pk r) rz RA 0 (fun i : Fin (rk r)=>i.succ) c all rep EI EW
    (fun i=>iv _ (L.dm i)) (fun i=>by simpa only [L.dz] using iw _ (L.dm i)) (fun i=>L.ad i r)
  have known x (xE : ∀ i,dot (E' i) x=0) : (∀ i,dot (v (L.A r i)) x=0) ∧ (∀ i,dot (v (L.D i)) x=0) := by
    have own (i : Fin (rk r)) : dot (v (L.A r i.succ)) x=0 := by
      simpa only [E',E,joinVectors,Fin.addCases_left] using xE (Fin.castAdd 1 i)
    refine ⟨?_,fun i=>?_⟩
    · intro j
      refine Fin.cases (motive:=fun j=>dot (v (L.A r j)) x=0) ?_ own j
      have sum := congrArg (dot x) (L.lz r)
      rw [AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.dot_zero_right,AwgnFieldProjection.finSum_succ] at sum
      have H0 (i : Fin (rk r)) : L.l r i.succ*dot x (v (L.A r i.succ))=0 := by
        rw [dot_comm x,own,AwgnFieldToolkit.mul_zero]
      simp only [H0,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] at sum
      have L0 := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show L.l r 0≠0 by have u:=L.lp r 0;grind only)
      have T := congrArg (fun u:R=>u*(1/L.l r 0)) sum
      rw [dot_comm]
      grind only
    · simpa only [E',V,joinVectors,Fin.addCases_right] using xE (Fin.natAdd (rk r) i)
  obtain ⟨σ,ss,⟨PA⟩⟩ := one_guard_terminal_probe_span W W0 WL o H Q Sa Ga fr pk iw iv sp r q rq A ag Ai ba E' known
    act.σ act.ss act.θ act.tp act.tm act.rate act.probe
  let ρ := fun t=>act.σ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences act.σ σ act.ss ss
  have yz i : y i=(fun _=>0) := vanishes_if_spanning_polar_orthogonal V (b (Fin.natAdd 2 i)) (y i)
    (by simpa only [Fin.addCases_right] using be (Fin.natAdd 2 i)) (fun a=>perpF a (all a) i)
  have bz : (pk q).val=(fun _=>0) := vanishes_if_spanning_polar_orthogonal V (b (Fin.castAdd f q)) (pk q).val
    (by simpa only [Fin.addCases_left] using be (Fin.castAdd f q)) (fun a=>perp a (all a) q rq)
  have wz : (pk q).weight=1 := by
    have P0 := (pk q).mass
    rw [bz] at P0
    have C : coordSize (fun _ : Fin (n+5)=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
    rwa [C,AwgnFieldToolkit.add_zero] at P0
  let pc := (pk q).rebase ρ rs
  let PB := pc.asPrepared (fun t=>sp (ρ t))
  have zero k : RealConverges (fun t=>orthogonalResidual (fun i=>W (ρ t) (PB.p i)) (PB.hp t)
      (coordinates (fun j=>Z (ρ t) (L.A q j)) (pc.α t)) k) 0 := by
    have wq : 0<pc.weight := by change 0<(pk q).weight;rw [wz];grind only
    have C := pc.valL k
    change RealConverges _ ((pk q).val k) at C
    rw [congrFun bz k] at C
    have E := recovery_limit_when_weight_positive _ _ _ _ wq pc.weightL C
    rw [show (0:R)/pc.weight=0 by grind only] at E
    exact E
  have tgt := two_heterogeneous_zero_merges_target_edges (fun t=>W (ρ t)) (fun t=>Z (ρ t)) o
    (fun D=>D∈base) (fun t=>s (ρ t)) K Sa (fun t=>sp (ρ t)) A (L.A q) ag (L.am q) ba
    (fun t=>act.θ (σ t)) pc.α (fun t i=>le_of_lt (act.tp (σ t) i)) (fun t i=>le_of_lt (pc.ap t i))
    (fun t=>act.tm (σ t)) pc.am PA (PB.toZero zero) F fg fA fB
    (fun i j=>by simpa only [congrFun (yz i) j] using limit_along_strict_steps _ _ (yf i j) ρ rs)
  exact ⟨⟨ρ,rs,(rk r+1)+1,rk q+1,A,L.A q,by omega,by omega,ag,L.am q,ba,fA,fB,(fun t=>act.θ (σ t)),pc.α,
    (fun t i=>le_of_lt (act.tp (σ t) i)),(fun t i=>le_of_lt (pc.ap t i)),(fun t=>act.tm (σ t)),pc.am,tgt⟩⟩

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
