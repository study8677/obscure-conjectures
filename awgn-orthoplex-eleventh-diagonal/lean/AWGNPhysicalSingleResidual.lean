import AWGNPhysicalMixedGroupLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum finSum_scale finSum_sub
  finSum_partition finSum_nonneg CoordinateIndependent)

/-- A balanced heavy group interacting with one bounded residual. This is
the two-block version of the projection estimate; no other heavy group. -/
theorem physical_single_residual_budget {a f d : Nat}
    (x y : Fin (a+f)→Fin d→R) (T K s LA : R)
    (ht : 0<T) (hk : 0≤K) (hs : s=1/T)
    (hu : ∀ i,dot (x i) (x i)=1 ∧ dot (y i) (y i)=1)
    (cap : ∀ i j,i≠j→
      (T*T)*dot (x i) (x j)≤K ∧ (T*T)*dot (x i) (y j)≤K ∧
      (T*T)*dot (y i) (x j)≤K ∧ (T*T)*dot (y i) (y j)≤K)
    (α : Fin a→R) (hα : ∀ i,0≤α i) (hm : finSum α=1) (r : Fin f)
    (h : CoordinateIndependent (physicalAxis x y)) :
    let X := scaledCenter x y T
    let V := physicalAxis x y
    let N := siteProfile X
    let C := K+1
    let A := coordinates (fun i=>X (Fin.castAdd f i)) α
    let B := X (Fin.natAdd a r)
    let P := 2*C*finSum (fun i=>α i*N (Fin.castAdd f i))
    let Q := C*N (Fin.natAdd a r)
    let SF := finSum (fun l : Fin f=>N (Fin.natAdd a l)*N (Fin.natAdd a l))
    (∀ i,N (Fin.castAdd f i)≤LA*α i)→
    (C*s*s)*finSum (fun i=>N i*N i)≤1/2→
    realAbs (dot A B-dot (orthogonalResidual V h A) (orthogonalResidual V h B))≤
        P*s*s*LA*(K-dot A B)+P*Q*s*s*SF := by
  intro X V N C A B P Q SF bal small
  let ia := fun i : Fin a=>Fin.castAdd f i
  let jf := fun j : Fin f=>Fin.natAdd a j
  let g := projectionCoefficients V h A
  let u := fun i=>dot B (V i)
  let D := fun i : Fin a=>K-dot (X (ia i)) B
  have ne i : ia i≠jf r := by
    intro e
    have H := congrArg (fun x : Fin (a+f)=>x.val) e
    change i.val=a+r.val at H
    omega
  have st : s*T=1 := by rw [hs]; exact AwgnFieldToolkit.div_mul_cancel (by grind)
  have s0 : 0≤s := by rw [hs]; exact AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ ht)
  have C0 : 0≤C := by dsimp [C];grind
  have cs := AwgnFieldToolkit.mul_nonneg C0 s0
  have css := AwgnFieldToolkit.mul_nonneg cs s0
  have n0 i : 0≤N i := by have F := site_profile_ge_one X i; grind
  obtain ⟨aH,av⟩ := physical_pair_matrix_profiles x y T K ht hk hu cap
  have Gs : (K+1)/T=C*s := by
    have J := AwgnFieldToolkit.div_mul_cancel (a:=K+1) (show T≠0 by grind)
    dsimp [C]
    have U : ((K+1)/T-(K+1)*s)*T=0 := by grind
    grind
  have Gss : (K+1)/(T*T)=C*s*s := by
    have J := AwgnFieldToolkit.div_mul_cancel (a:=K+1) (show T*T≠0 by
      have P := AwgnFieldToolkit.mul_pos ht ht; grind)
    dsimp [C]
    have U : ((K+1)/(T*T)-(K+1)*s*s)*(T*T)=0 := by grind
    grind
  have GH i j : realAbs (axisDefect V i j)≤(C*s*s)*N i*N j := by
    have L := aH i j
    change realAbs (axisDefect V i j)≤((K+1)/(T*T))*N i*N j at L
    rwa [Gss] at L
  have GV i j : realAbs (dot (X i) (V j))≤(C*s)*N i*N j := by
    have L := av i j
    change realAbs (dot (X i) (V j))≤((K+1)/T)*N i*N j at L
    rwa [Gs] at L
  have p0 : 0≤P := by
    have H := finSum_nonneg (fun i=>α i*N (ia i)) (fun i=>AwgnFieldToolkit.mul_nonneg (hα i) (n0 _))
    dsimp [P]
    have P' := AwgnFieldToolkit.mul_nonneg C0 H
    grind
  have G l : realAbs (g l)≤P*s*N l := by
    have E := (weighted_source_profile V h (fun i=>X (ia i)) α (fun i=>N (ia i)) N
      (C*s) (C*s*s) cs css hα (fun i=>n0 _) n0 GH small (fun i j=>GV (ia i) j) l).2
    change realAbs (g l)≤_ at E
    have A : 2*(C*s*finSum (fun i=>α i*N (ia i)))*N l=P*s*N l := by dsimp [P,ia];grind
    rwa [A] at E
  have U l : realAbs (u l)≤Q*s*N l := by
    have H := GV (jf r) l
    change realAbs (u l)≤_ at H
    have J : (C*s)*N (jf r)*N l=Q*s*N l := by dsimp [Q,jf];grind
    rwa [J] at H
  have D0 i : 0≤D i := by
    obtain ⟨A,B,C,Dd⟩ := cap (ia i) (jf r) (ne i)
    exact (physical_pair_sharp_box x y T K A B C Dd).1
  have uD i : realAbs (u (ia i))≤s*D i := by
    obtain ⟨A,B,C,Dd⟩ := cap (ia i) (jf r) (ne i)
    have I := (physical_pair_sharp_box x y T K A B C Dd).2.2.1
    change realAbs (T*u (ia i))≤D i at I
    have E := abs_bound_from_positive_scale _ _ _ ht I
    have J := AwgnFieldToolkit.div_mul_cancel (a:=D i) (show T≠0 by grind)
    have O : (D i/T-s*D i)*T=0 := by grind
    have G : D i/T=s*D i := by grind
    rwa [G] at E
  have Dsum : finSum (fun i=>α i*D i)=K-dot A B := by
    unfold D
    have E : (fun i=>α i*(K-dot (X (ia i)) B)) =
      (fun i=>K*α i-α i*dot B (X (ia i))) := by
      funext i
      rw [dot_comm (X (ia i))]
      grind
    rw [E,finSum_sub,finSum_scale,hm,dot_comm A,dot_coordinates]
    grind
  have cA := profile_source_dot_bound (fun i=>N (ia i)) α D
    (fun i=>g (ia i)) (fun i=>u (ia i)) P s LA D0 p0 s0 bal (fun i=>G _) uD
  have cF := profile_finite_dot_bound (fun i=>N (jf i)) (fun i=>g (jf i)) (fun i=>u (jf i))
    P Q s (fun i=>G _) (fun i=>U _)
  rw [Dsum] at cA
  rw [projection_as_pair_score_correction,finSum_partition]
  change realAbs (finSum (fun i=>g (ia i)*u (ia i))+finSum (fun j=>g (jf j)*u (jf j)))≤_
  have X₀ := realAbs_bounds (finSum (fun i=>g (ia i)*u (ia i)))
  have Y₀ := realAbs_bounds (finSum (fun j=>g (jf j)*u (jf j)))
  change realAbs (finSum (fun j=>g (jf j)*u (jf j)))≤P*Q*s*s*SF at cF
  exact multiscale_abs_of_box _ _ ⟨by grind,by grind⟩

theorem physical_single_residual_limit {a f d : Nat}
    (x y : Nat→Fin (a+f)→Fin d→R) (T LA : Nat→R) (K : R)
    (ht : ∀ t,0<T t) (hk : 0≤K) (hLA : ∀ t,0≤LA t)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (α : Nat→Fin a→R) (hα : ∀ t i,0≤α t i) (hm : ∀ t,finSum (α t)=1) (r : Fin f)
    (h : ∀ t,CoordinateIndependent (physicalAxis (x t) (y t))) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    let V := fun t=>physicalAxis (x t) (y t)
    let N := fun t=>siteProfile (X t)
    let s := fun t=>(1:R)/T t
    let C := K+1
    let A := fun t=>coordinates (fun i=>X t (Fin.castAdd f i)) (α t)
    let B := fun t=>X t (Fin.natAdd a r)
    let P := fun t=>2*C*finSum (fun i=>α t i*N t (Fin.castAdd f i))
    let Q := fun t=>C*N t (Fin.natAdd a r)
    let SF := fun t=>finSum (fun l : Fin f=>N t (Fin.natAdd a l)*N t (Fin.natAdd a l))
    let U := fun t=>dot (A t) (B t)
    let W := fun t=>dot (orthogonalResidual (V t) (h t) (A t)) (orthogonalResidual (V t) (h t) (B t))
    (∀ t i,N t (Fin.castAdd f i)≤LA t*α t i)→
    (∀ t,(C*s t*s t)*finSum (fun i=>N t i*N t i)≤1/2)→
    RealConverges (fun t=>P t*s t*s t*LA t) 0→
    RealConverges (fun t=>P t*Q t*s t*s t*SF t) 0→
    (∃ L : R,∃ N : Nat,∀ t,N≤t→L≤W t)→
    RealConverges (fun t=>U t-W t) 0 := by
  intro X V N s C A B P Q SF U W bal small hA hB hL
  let av := fun t=>P t*s t*s t*LA t
  let bv := fun t=>P t*Q t*s t*s t*SF t
  have c0 : 0≤C := by dsimp [C];grind
  have sp t : 0≤s t := AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ (ht t))
  have n0 t i : 0≤N t i := by have T:=site_profile_ge_one (X t) i;grind
  have p0 t : 0≤P t := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (by grind) c0)
    (finSum_nonneg _ (fun i=>AwgnFieldToolkit.mul_nonneg (hα t i) (n0 t _)))
  have q0 t : 0≤Q t := AwgnFieldToolkit.mul_nonneg c0 (n0 t _)
  have sf0 t : 0≤SF t := finSum_nonneg _ (fun _=>AwgnFieldToolkit.mul_nonneg (n0 t _) (n0 t _))
  have av0 t : 0≤av t := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (p0 t) (sp t)) (sp t)) (hLA t)
  have bv0 t : 0≤bv t := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.mul_nonneg (p0 t) (q0 t)) (sp t)) (sp t)) (sf0 t)
  have hU t : U t≤K := by
    change dot (A t) (B t)≤K
    rw [dot_comm,dot_coordinates]
    have J i : dot (B t) (X t (Fin.castAdd f i))≤K := by
      have ne : Fin.natAdd a r≠Fin.castAdd f i := by
        intro e
        have J := congrArg (fun x : Fin (a+f)=>x.val) e
        change a+r.val=i.val at J
        omega
      obtain ⟨p,q,u,v⟩ := cap t _ _ ne
      have H := (physical_pair_sharp_box (x t) (y t) (T t) K p q u v).1
      change 0≤K-dot (B t) (X t (Fin.castAdd f i)) at H
      grind
    have H := AwgnFieldProjection.finSum_le
      (fun i=>α t i*dot (B t) (X t (Fin.castAdd f i))) (fun i=>K*α t i)
      (fun i=>by
        have E := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (J i) (hα t i)
        grind)
    rw [finSum_scale,hm t] at H
    grind
  obtain ⟨L,hL⟩ := hL
  refine vanishing_projection_error_from_bounded_projected K L hA hB av0 bv0 hU hL ?_
  intro t
  exact physical_single_residual_budget (x t) (y t) (T t) K (s t) (LA t)
    (ht t) hk rfl (hu t) (cap t) (α t) (hα t) (hm t) r (h t) (bal t) (small t)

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
