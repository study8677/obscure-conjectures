import AWGNFourRayLimitBudgets

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)

theorem half_converging_balanced_coefficient (u : Nat→R)
    (h : RealConverges (fun t=>2*u t) 0) : RealConverges u 0 := by
  intro ε he
  obtain ⟨N,H⟩ := h (2*ε) (by grind)
  exact ⟨N,fun t ht=>by have G:=H t ht;grind⟩

set_option maxHeartbeats 1000000 in
theorem physical_four_ray_both_sides {d : Nat}
    (x y : Nat→Fin 5→Fin d→R) (T LA LB : Nat→R) (K : R)
    (ht : ∀ t,0<T t) (hk : 0≤K) (hLA : ∀ t,0≤LA t) (hLB : ∀ t,0≤LB t)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (α β : Nat→Fin 2→R) (hα : ∀ t i,0≤α t i) (mα : ∀ t,finSum (α t)=1)
    (hβ : ∀ t j,0≤β t j) (mβ : ∀ t,finSum (β t)=1)
    (hi : ∀ t,CoordinateIndependent (physicalAxis (x t) (y t)))
    (E F : Nat→Fin d→R) (dE dF dZ : Fin d→R) (z : R)
    (limE : ∀ j,RealConverges (fun t=>E t j) (dE j))
    (limF : ∀ j,RealConverges (fun t=>F t j) (dF j))
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    let V := fun t=>physicalAxis (x t) (y t)
    let N := fun t=>siteProfile (X t)
    let C := K+1
    let s := fun t=>(1:R)/T t
    let A := fun t=>groupedA (a:=2) (b:=2) (f:=1) (X t) (α t)
    let B := fun t=>groupedB (a:=2) (b:=2) (f:=1) (X t) (β t)
    let P := fun t=>2*C*finSum (fun i=>α t i*N t (triA (b:=2) (f:=1) i))
    let Q := fun t=>2*C*finSum (fun j=>β t j*N t (triB (a:=2) (f:=1) j))
    let ar := fun t=>orthogonalResidual (V t) (hi t) (A t)
    let br := fun t=>orthogonalResidual (V t) (hi t) (B t)
    let Rj := fun t j=>orthogonalResidual (V t) (hi t) (X t j)
    (∀ t i,N t (triA (b:=2) (f:=1) i)≤LA t*α t i)→
    (∀ t j,N t (triB (a:=2) (f:=1) j)≤LB t*β t j)→
    (∀ t,(C*s t*s t)*finSum (fun i=>N t i*N t i)≤1/2)→
    (∀ i,RealConverges (fun t=>s t*N t i) 0)→
    RealConverges (fun t=>P t*s t*s t*LA t) 0→
    RealConverges (fun t=>Q t*s t*s t*LB t) 0→
    (∀ t,dot (ar t) (br t)=0)→
    (∀ t,∃ c:R,ar t=(fun j=>c*F t j))→
    (∀ t,∃ c:R,br t=(fun j=>c*E t j))→
    DivergesPositively (fun t=>α t 0*dot (E t) (Rj t (triA (a:=2) (b:=2) (f:=1) 0)))→
    DivergesPositively (fun t=>β t 0*dot (F t) (Rj t (triB (a:=2) (b:=2) (f:=1) 0)))→
    (∀ j,RealConverges (fun t=>Rj t (triF (a:=2) (b:=2) (0:Fin 1)) j) (dZ j))→
    RealConverges (fun t=>N t (triF (a:=2) (b:=2) (0:Fin 1))) z→
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→24-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  intro X V N C s A B P Q ar br Rj ba bb small shr aLim bLim ort lineA lineB ampA ampB limZ hNZ
  let ia := triA (a:=2) (b:=2) (f:=1)
  let ib := triB (a:=2) (b:=2) (f:=1)
  let ir := triF (a:=2) (b:=2) (0:Fin 1)
  let u := fun t=>C*finSum (fun i=>α t i*N t (ia i))
  let v := fun t=>C*finSum (fun i=>β t i*N t (ib i))
  have hs t : 0≤s t := AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ (ht t))
  have hN t i : 0≤N t i := by have H:=site_profile_ge_one (X t) i;grind
  have halfA : RealConverges (fun t=>u t*s t*s t*LA t) 0 := by
    apply half_converging_balanced_coefficient
    have eq : (fun t=>P t*s t*s t*LA t)=(fun t=>2*(u t*s t*s t*LA t)) := by
      funext t;dsimp [P,u,ia];grind
    rwa [eq] at aLim
  have halfB : RealConverges (fun t=>v t*s t*s t*LB t) 0 := by
    apply half_converging_balanced_coefficient
    have eq : (fun t=>Q t*s t*s t*LB t)=(fun t=>2*(v t*s t*s t*LB t)) := by
      funext t;dsimp [Q,v,ib];grind
    rwa [eq] at bLim
  have mixedA := mixed_two_scaled_profiles_product_vanishes N s α β ia ib ir C z
    hs hN hα mα hβ mβ shr hNZ
  have mixedB := mixed_two_scaled_profiles_product_vanishes N s β α ib ia ir C z
    hs hN hβ mβ hα mα shr hNZ
  have ur : ∀ r : Fin 1,triF (a:=2) (b:=2) r=ir := by
    intro r
    have H : r=0 := by omega
    rw [H]
  have left := physical_oriented_four_ray_side x y T LA LB K ht hk hLA hLB hu cap α β hα mα hβ mβ hi
    F dF dZ z limF ba bb small aLim halfB (scaled_profile_square_sum_vanishes N s ib C shr)
    (by simpa only [ur] using mixedA) ort lineA ampB limZ hNZ
  let xs := fun t i=>x t (swapFourRayPairs i)
  let ys := fun t i=>y t (swapFourRayPairs i)
  let his := fun t=>physical_pair_axes_swap (x t) (y t) (hi t)
  have units t i := hu t (swapFourRayPairs i)
  have caps t i j (ne : i≠j) :=
    cap t (swapFourRayPairs i) (swapFourRayPairs j) (fun H=>ne
      ((swap_four_ray_pairs_involutive i).symm.trans ((congrArg swapFourRayPairs H).trans (swap_four_ray_pairs_involutive j))))
  have sm t : (C*s t*s t)*finSum (fun i=>siteProfile (scaledCenter (xs t) (ys t) (T t)) i*
      siteProfile (scaledCenter (xs t) (ys t) (T t)) i)≤1/2 := by
    rw [physical_pair_scaled_profile_budget_swap (x t) (y t) (T t)]
    exact small t
  have Nsw t i : siteProfile (scaledCenter (xs t) (ys t) (T t)) i=N t (swapFourRayPairs i) := rfl
  have Xsw t i : scaledCenter (xs t) (ys t) (T t) i=X t (swapFourRayPairs i) := rfl
  have ARsw t : groupedA (a:=2) (b:=2) (f:=1) (scaledCenter (xs t) (ys t) (T t)) (β t)=B t := by
    unfold groupedA B groupedB
    simp only [Xsw,swap_four_ray_source]
  have BRsw t : groupedB (a:=2) (b:=2) (f:=1) (scaledCenter (xs t) (ys t) (T t)) (α t)=A t := by
    unfold groupedB A groupedA
    simp only [Xsw,swap_four_ray_receiver]
  have O t U : orthogonalResidual (physicalAxis (xs t) (ys t)) (his t) U=orthogonalResidual (V t) (hi t) U :=
    physical_pair_residual_swap (x t) (y t) (hi t) U
  have RA t : orthogonalResidual (physicalAxis (xs t) (ys t)) (his t)
      (groupedA (a:=2) (b:=2) (f:=1) (scaledCenter (xs t) (ys t) (T t)) (β t))=br t := by
    rw [ARsw,O]
  have RB t : orthogonalResidual (physicalAxis (xs t) (ys t)) (his t)
      (groupedB (a:=2) (b:=2) (f:=1) (scaledCenter (xs t) (ys t) (T t)) (α t))=ar t := by
    rw [BRsw,O]
  have RJ t i : orthogonalResidual (physicalAxis (xs t) (ys t)) (his t)
      (scaledCenter (xs t) (ys t) (T t) i)=Rj t (swapFourRayPairs i) := by
    rw [Xsw,O]
  have sir : swapFourRayPairs ir=ir := swap_four_ray_residual
  have ampS : DivergesPositively (fun t=>α t 0*dot (E t)
      (orthogonalResidual (physicalAxis (xs t) (ys t)) (his t)
        (scaledCenter (xs t) (ys t) (T t) (ib 0)))) := by
    simpa only [RJ,ib,swap_four_ray_receiver] using ampA
  have zlS j : RealConverges (fun t=>orthogonalResidual (physicalAxis (xs t) (ys t)) (his t)
      (scaledCenter (xs t) (ys t) (T t) ir) j) (dZ j) := by
    simpa only [RJ,sir] using limZ j
  have right := physical_oriented_four_ray_side xs ys T LB LA K ht hk hLB hLA units caps β α hβ mβ hα mα his
    E dE dZ z limE
    (fun t i=>by simpa only [Nsw,swap_four_ray_source] using bb t i)
    (fun t i=>by simpa only [Nsw,swap_four_ray_receiver] using ba t i) sm
    (by simpa only [Nsw,swap_four_ray_source] using bLim)
    (by simpa only [Nsw,swap_four_ray_receiver] using halfA)
    (by simpa only [Nsw,swap_four_ray_receiver] using scaled_profile_square_sum_vanishes N s ia C shr)
    (by simpa only [Nsw,swap_four_ray_source,swap_four_ray_receiver,ur,sir] using mixedB)
    (fun t=>by dsimp only; rw [RA,RB]; exact (dot_comm (br t) (ar t)).trans (ort t))
    (fun t=>by dsimp only; rw [RA]; exact lineB t) ampS zlS
    (by simpa only [Nsw,swap_four_ray_residual] using hNZ)
  have cross : RealConverges (fun t=>dot (A t) (B t)) 0 := left.1
  have ll : RealConverges (fun t=>dot (A t) (X t ir)) 0 := left.2
  have rr : RealConverges (fun t=>dot (B t) (X t ir)) 0 := by
    simpa only [ARsw,Xsw,swap_four_ray_residual] using right.2
  exact physical_four_ray_edges_lower x y T α β hα hβ mα mβ φ hφ0 hφ1 cross ll rr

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
