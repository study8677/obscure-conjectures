import AWGNPhysicalReceiverNormalized
import AWGNFourRaySideLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum CoordinateIndependent)

/-- Transfer from an exact projected cross to the original physical score.
    The sequence formulation makes explicit the small coefficients needed;
    neither a finite receiver score bound nor an aggregate limit is assumed. -/
theorem general_physical_oriented_four_ray_side {d f : Nat}
    (x y : Nat→Fin (4+f)→Fin d→R) (T LA LB : Nat→R) (K : R)
    (ht : ∀ t,0<T t) (hk : 0≤K) (hLA : ∀ t,0≤LA t) (hLB : ∀ t,0≤LB t)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (α β : Nat→Fin 2→R) (hα : ∀ t i,0≤α t i) (mα : ∀ t,finSum (α t)=1)
    (hβ : ∀ t j,0≤β t j) (mβ : ∀ t,finSum (β t)=1)
    (hi : ∀ t,CoordinateIndependent (physicalAxis (x t) (y t)))
    (F : Nat→Fin d→R) (dF : Fin d→R) (dZ : Fin f→Fin d→R) (z : Fin f→R)
    (limF : ∀ j,RealConverges (fun t=>F t j) (dF j)) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    let V := fun t=>physicalAxis (x t) (y t)
    let N := fun t=>siteProfile (X t)
    let C := K+1
    let s := fun t=>(1:R)/T t
    let A := fun t=>groupedA (a:=2) (b:=2) (f:=f) (X t) (α t)
    let B := fun t=>groupedB (a:=2) (b:=2) (f:=f) (X t) (β t)
    let P := fun t=>2*C*finSum (fun i=>α t i*N t (triA (b:=2) (f:=f) i))
    let Q := fun t=>C*finSum (fun j=>β t j*N t (triB (a:=2) (b:=2) (f:=f) j))
    let SB := fun t=>finSum (fun j : Fin 2=>N t (triB (a:=2) (b:=2) (f:=f) j)*N t (triB (a:=2) (b:=2) (f:=f) j))
    let SF := fun t=>finSum (fun j : Fin f=>N t (triF (a:=2) (b:=2) j)*N t (triF (a:=2) (b:=2) j))
    let ar := fun t=>orthogonalResidual (V t) (hi t) (A t)
    let br := fun t=>orthogonalResidual (V t) (hi t) (B t)
    let Rj := fun t j=>orthogonalResidual (V t) (hi t) (X t j)
    (∀ t i,N t (triA (b:=2) (f:=f) i)≤LA t*α t i)→
    (∀ t j,N t (triB (a:=2) (b:=2) (f:=f) j)≤LB t*β t j)→
    (∀ t,(C*s t*s t)*finSum (fun i=>N t i*N t i)≤1/2)→
    RealConverges (fun t=>P t*s t*s t*LA t) 0→
    RealConverges (fun t=>Q t*s t*s t*LB t) 0→
    RealConverges (fun t=>C*s t*s t*SB t) 0→
    RealConverges (fun t=>P t*Q t*s t*s t*SF t) 0→
    (∀ t,dot (ar t) (br t)=0)→
    (∀ t,∃ c:R,ar t=(fun j=>c*F t j))→
    DivergesPositively (fun t=>β t 0*dot (F t) (Rj t (triB (a:=2) (b:=2) (f:=f) 0)))→
    (∀ r j,RealConverges (fun t=>Rj t (triF (a:=2) (b:=2) r) j) (dZ r j))→
    (∀ r,RealConverges (fun t=>N t (triF (a:=2) (b:=2) r)) (z r))→
    RealConverges (fun t=>dot (A t) (B t)) 0 ∧
    ∀ r,RealConverges (fun t=>dot (A t) (X t (triF (a:=2) (b:=2) r))) 0 := by
  intro X V N C s A B P Q SB SF ar br Rj balA balB small aa bb rr ff ort line amp limZ hNZ
  let E := fun t=>K-dot (A t) (B t)
  have cross := physical_mixed_group_projection_limit (a:=2) (b:=2) (f:=f) x y T LA LB K
    ht hk hLA hLB hu cap α β hα hβ mα mβ hi balA balB small aa bb rr ff
    ⟨0,0,fun t _=>by change 0≤dot (ar t) (br t);rw [ort];exact AwgnFieldToolkit.le_refl⟩
  change RealConverges (fun t=>dot (A t) (B t)-dot (ar t) (br t)) 0 at cross
  have ce : (fun t=>dot (A t) (B t)-dot (ar t) (br t))=(fun t=>dot (A t) (B t)) := by
    funext t
    rw [ort];grind
  rw [ce] at cross
  refine ⟨cross,?_⟩
  intro r
  have Ecv := limit_sub _ _ _ _ (limit_const K) cross
  rw [show K-0=K by grind] at Ecv
  have Hv := cross_receiver_envelope_vanishes _ _ _ _ E K aa bb rr ff Ecv
  have bnd t := physical_normalized_receiver_budgets (a:=2) (b:=2) (f:=f) (x t) (y t) (T t)
    K (s t) (LA t) (LB t) (ht t) hk rfl (hLA t) (hLB t) (hu t) (cap t)
    (α t) (β t) (hα t) (mα t) (hβ t) (mβ t) (hi t) (balA t) (balB t) (small t)
  have βb t : 0≤β t 0 ∧ β t 0≤1 := by
    refine ⟨hβ t 0,?_⟩
    have G := finite_sum_entry_le _ (hβ t) 0
    rwa [mβ t] at G
  exact (four_ray_oriented_side_limit ar F (fun t=>Rj t (triB (a:=2) (b:=2) (f:=f) 0))
    (fun t=>Rj t (triF (a:=2) (b:=2) r)) (fun t=>β t 0) dF (dZ r) K (C*z r)
    (fun t=>dot (A t) (X t (triB (a:=2) (b:=2) (f:=f) 0)))
    (fun t=>dot (A t) (X t (triF (a:=2) (b:=2) r))) _ _ E
    (fun t=>C*N t (triF (a:=2) (b:=2) r)) line limF (limZ r) amp aa Hv Ecv
    (limit_mul _ _ _ _ (limit_const C) (hNZ r)) (fun t=>(bnd t).1.1) (fun t=>(bnd t).1.2.2.2.2.2)
    (fun t=>AwgnFieldToolkit.mul_nonneg (by dsimp [C];grind)
      (by have H:=site_profile_ge_one (X t) (triF (a:=2) (b:=2) r);grind))
    βb (fun t=>((bnd t).2.1 0).1) (fun t=>((bnd t).2.2 r).1) (fun t=>((bnd t).2.1 0).2.1)
    (fun t=>((bnd t).2.1 0).2.2) (fun t=>((bnd t).2.2 r).2)).2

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
