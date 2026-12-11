import AWGNPairTriangleLocalAxes
import AWGNPairTriangleTwoRegularRebase
import AWGNSimplexRegularFirstHistoryFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

def pairTriangleGuardSites {m b : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {d : Nat}
    {v : CentroidBlock m→Fin d→R} (L : PairTriangleTwoRegularLabels base ω v)
    (r : Fin 2) (pick : Fin b→Fin 2) : Fin (pairTriangleArity r+b)→CentroidBlock m :=
  Fin.addCases (L.A r) (fun j=>L.D (pick j))

def pairTriangleGuardProbes {m b : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {d : Nat}
    {v : CentroidBlock m→Fin d→R} (L : PairTriangleTwoRegularLabels base ω v)
    (r : Fin 2) (pick : Fin b→Fin 2) : Fin (pairTriangleBlockRank r+b)→Fin d→R :=
  joinVectors (fun i=>v (L.A r (pairTriangleLocalTail r i))) (fun i=>v (L.D (pick i)))

theorem PairTriangleTwoRegularLabels.guard_sites_mem {m d b : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    (L : PairTriangleTwoRegularLabels base ω v) (r : Fin 2) (p : Fin b→Fin 2)
    (i : Fin (pairTriangleArity r+b)) : pairTriangleGuardSites L r p i∈base :=
  Fin.addCases (motive:=fun i=>pairTriangleGuardSites L r p i∈base)
    (fun i=>by simpa only [pairTriangleGuardSites,Fin.addCases_left] using L.am r i)
    (fun i=>by simpa only [pairTriangleGuardSites,Fin.addCases_right] using L.dm (p i)) i

theorem PairTriangleTwoRegularLabels.guard_sites_disjoint {m d b : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    (L : PairTriangleTwoRegularLabels base ω v) (r : Fin 2) (p : Fin b→Fin 2)
    (D : CentroidBlock m) (h : ∀ j,D≠L.A r j) (hD : ∀ j,D≠L.D (p j)) :
    ∀ i,D≠pairTriangleGuardSites L r p i :=
  Fin.addCases (motive:=fun i=>D≠pairTriangleGuardSites L r p i)
    (fun i=>by simpa only [pairTriangleGuardSites,Fin.addCases_left] using h i)
    (fun i=>by simpa only [pairTriangleGuardSites,Fin.addCases_right] using hD i)

theorem PairTriangleTwoRegularLabels.guard_sites_injective {m d b : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    (L : PairTriangleTwoRegularLabels base ω v) (r : Fin 2) (p : Fin b→Fin 2) (pi : Function.Injective p) :
    Function.Injective (pairTriangleGuardSites L r p) :=
  fin_join_injective_disjoint (L.A r) (fun i=>L.D (p i)) (L.ai r)
    (fun _ _ h=>pi (L.di h)) (fun i j=>Ne.symm (L.ad (p j) r i))

set_option maxHeartbeats 16000000 in
theorem PairTriangleTwoRegularDivergentPacket.activate_guard_subset {m n f b : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : PairTriangleTwoRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : PairTriangleTwoRegularDivergentPacket base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (mass : ∀ B∈base,ω B+coordSize (v B)=1)
    (r : Fin 2) (wz : (P.pk r).weight=0)
    (p : Fin b→Fin 2) (pi : Function.Injective p) (c : Fin b→R) (cp : ∀ i,0<c i)
    (rep : (P.pk r).val=(fun j=> -(coordinates (fun i=>v (L.D (p i))) c j))) :
    Nonempty (ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
      (pairTriangleGuardSites L r p) (pairTriangleGuardProbes L r p)) := by
  let E := fun i=>v (L.A r (pairTriangleLocalTail r i))
  let V := fun i=>v (L.D (p i))
  have EI : CoordinateIndependent (joinVectors E V) := AwgnFieldProjection.independent_orthogonal_join E V
    (L.local_tail_independent r) (independent_injective_owner_subframe _ L.dd p (fun _ _ h=>pi h))
    (fun i j=>L.eo r (pairTriangleLocalTail r i) (p j))
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
  have norm D (dg : D∈base) i : dot (P.W0 i) (v D)=0 :=
    geom.2.1 _ dg _ _ (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _)
      (P.iv _ dg) i
  have EW i j : dot (P.W0 i) (joinVectors E V j)=0 := Fin.addCases
    (motive:=fun j=>dot (P.W0 i) (joinVectors E V j)=0)
    (fun j=>by simpa only [joinVectors,Fin.addCases_left] using norm _ (L.am r (pairTriangleLocalTail r j)) i)
    (fun j=>by simpa only [joinVectors,Fin.addCases_right] using norm _ (L.dm (p j)) i) j
  obtain ⟨RA⟩ := P.centered_rates mass r wz
  exact physical_simplex_first_regular_activation P.W P.W0 geom.1 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
    K0 sp (L.A r) (fun i=>L.D (p i)) (L.am r) (fun i=>L.dm (p i)) (L.guard_sites_injective r p pi)
    v (P.pk r) wz RA (Fin.cast (pair_triangle_width_rank r) 0) (pairTriangleLocalTail r) c cp rep EI EW
    (fun i=>P.iv _ (L.dm (p i))) (fun i=>by simpa only [L.dz] using P.iw _ (L.dm (p i))) (fun i=>L.ad (p i) r)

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
