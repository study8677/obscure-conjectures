import AWGNDegenerateCommonBudget
import AWGNGeneralDegenerateRows

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_succ finSum_zero_size CoordinateIndependent)

theorem general_degenerate_singleton_common_budget {d f : Nat}
    (x y : Fin (3+f)→Fin d→R) (T K s LA : R)
    (ht : 0<T) (hk : 0≤K) (hs : s=1/T) (hLA : 0≤LA)
    (hu : ∀ i,dot (x i) (x i)=1 ∧ dot (y i) (y i)=1)
    (cap : ∀ i j,i≠j→
      (T*T)*dot (x i) (x j)≤K ∧ (T*T)*dot (x i) (y j)≤K ∧
      (T*T)*dot (y i) (x j)≤K ∧ (T*T)*dot (y i) (y j)≤K)
    (α : Fin 2→R) (hα : ∀ i,0≤α i) (ma : finSum α=1)
    (hi : CoordinateIndependent (physicalAxis x y)) :
    let X := scaledCenter x y T
    let V := physicalAxis x y
    let N := siteProfile X
    let C := K+1
    let A := coordinates (fun i=>X (general_degenerateFirst i)) α
    let B := X general_degenerateThird
    let n := N general_degenerateThird
    let P := 2*C*finSum (fun i=>α i*N (general_degenerateFirst i))
    let SF := finSum (fun r : Fin f=>N (general_degenerateFinite r)*N (general_degenerateFinite r))
    let Rj := fun j=>orthogonalResidual V hi (X j)
    let ar := orthogonalResidual V hi A
    let a := P*s*s*LA
    let b := C*(s*n)*(s*n)
    let bFinite := P*(C*n)*s*s*SF
    let E := K-dot A B
    let M := crossReceiverEnvelope a b b bFinite E
    (∀ i,N (general_degenerateFirst i)≤LA*α i)→
    C*s*s*finSum (fun i=>N i*N i)≤1/2→
    (0≤a ∧ 0≤b ∧ 0≤bFinite ∧ 0≤E ∧ 0≤M) ∧
    (dot A B≤K ∧ realAbs (dot A B-dot ar (Rj general_degenerateThird))≤(a+2*(1+a)*b)*E+(2*b*bFinite+bFinite)) ∧
    (∀ r : Fin f,dot A (X (general_degenerateFinite r))≤K ∧
       realAbs (dot A (X (general_degenerateFinite r))-dot ar (Rj (general_degenerateFinite r)))≤
       a*(K-dot A (X (general_degenerateFinite r)))+(C*N (general_degenerateFinite r))*M) := by
  intro X V N C A B n P SF Rj ar a b bFinite E M bal small
  have n0 : 0≤n := by have H:=site_profile_ge_one X general_degenerateThird;grind
  have G := physical_normalized_receiver_budgets (a:=2) (b:=1) (f:=f) x y T K s LA n
    ht hk hs hLA n0 hu cap α (fun _=>1) hα ma (fun _=>by grind)
    (by rw [finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero])
    hi bal (fun j=>by
      have eq : j=0 := by omega
      subst j
      change n≤n*1
      grind) small
  have oz (u : Fin 1→R) : finSum u=u 0 := by rw [finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero]
  have Br : groupedB (a:=2) (b:=1) (f:=f) X (fun _=>1)=B := by
    unfold groupedB
    have eq : (fun j : Fin 1=>X (triB (a:=2) (f:=f) j))=(fun _=>B) := by
      funext j
      have E : j=0 := by omega
      subst j
      rfl
    rw [eq,coordinates_single_scalar]
    funext j
    grind
  have bb : ((C*n)*s*s*n)=b := by dsimp [b];grind
  have rb : C*s*s*(n*n)=b := by dsimp [b];grind
  have M' :
    crossReceiverEnvelope a ((C*n)*s*s*n) (C*s*s*(n*n)) bFinite (K-dot A (groupedB (a:=2) (b:=1) (f:=f) X (fun _=>1)))=M := by
    rw [bb,rb,Br]
  have ⟨G0,G1,G2⟩ := G
  have E0 : 0≤E := by
    have P := G0.2.2.2.2.1
    change 0≤K-dot A (groupedB (a:=2) (b:=1) (f:=f) X (fun _=>1)) at P
    rwa [Br] at P
  have a0 : 0≤a := G0.1
  have b0 : 0≤b := by
    have P := G0.2.1
    rw [oz] at P
    change 0≤(C*(1*n))*s*s*n at P
    rwa [Lean.Grind.Semiring.one_mul,bb] at P
  have f0 : 0≤bFinite := by
    have H := G0.2.2.2.1
    rw [oz] at H
    change 0≤P*(C*(1*n))*s*s*SF at H
    rwa [Lean.Grind.Semiring.one_mul] at H
  -- The third displayed bound is used below, without imposing convergence of E.
  refine ⟨⟨a0,b0,f0,E0,cross_receiver_envelope_nonnegative _ _ _ _ _ a0 b0 b0 f0 E0⟩,?_,?_⟩
  · have H := G1 (0:Fin 1)
    refine ⟨H.1,?_⟩
    have Q := H.2.2
    simp only [oz] at Q
    change realAbs (1*(dot A B-dot ar (Rj general_degenerateThird)))≤
      a*(K-dot A (groupedB (a:=2) (b:=1) (f:=f) X (fun _=>1)))+
        crossReceiverEnvelope a ((C*(1*n))*s*s*n) (C*s*s*(n*n)) (P*(C*(1*n))*s*s*SF)
          (K-dot A (groupedB (a:=2) (b:=1) (f:=f) X (fun _=>1))) at Q
    simp only [Lean.Grind.Semiring.one_mul,bb,rb,Br] at Q
    unfold crossReceiverEnvelope at Q
    change realAbs (dot A B-dot ar (Rj general_degenerateThird))≤(a+2*(1+a)*b)*E+(2*b*bFinite+bFinite)
    dsimp [E]
    grind
  · intro r
    have H := G2 r
    refine ⟨H.1,?_⟩
    have Q := H.2
    simp only [oz] at Q
    change realAbs (dot A (X (general_degenerateFinite r))-dot ar (Rj (general_degenerateFinite r)))≤
      a*(K-dot A (X (general_degenerateFinite r)))+(C*N (general_degenerateFinite r))*
        crossReceiverEnvelope a ((C*(1*n))*s*s*n) (C*s*s*(n*n)) (P*(C*(1*n))*s*s*SF)
          (K-dot A (groupedB (a:=2) (b:=1) (f:=f) X (fun _=>1))) at Q
    simp only [Lean.Grind.Semiring.one_mul] at Q
    change realAbs (dot A (X (general_degenerateFinite r))-dot ar (Rj (general_degenerateFinite r)))≤
      a*(K-dot A (X (general_degenerateFinite r)))+(C*N (general_degenerateFinite r))*
        crossReceiverEnvelope a ((C*n)*s*s*n) (C*s*s*(n*n)) bFinite
          (K-dot A (groupedB (a:=2) (b:=1) (f:=f) X (fun _=>1))) at Q
    rwa [M'] at Q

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
