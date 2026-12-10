import AWGNCrossReceiverLimits
import AWGNPhysicalMixedGroupLimit
import AWGNWeightedSiteProfileLimits
import AWGNNormalizedBalance

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_nonneg finSum_le finSum_scale)

theorem physical_normalized_receiver_budgets {a b f d : Nat}
    (x y : Fin ((a+b)+f)→Fin d→R) (T K s LA LB : R)
    (ht : 0<T) (hk : 0≤K) (hs : s=1/T) (hLA : 0≤LA) (hLB : 0≤LB)
    (hu : ∀ i,dot (x i) (x i)=1 ∧ dot (y i) (y i)=1)
    (cap : ∀ i j,i≠j→
      (T*T)*dot (x i) (x j)≤K ∧ (T*T)*dot (x i) (y j)≤K ∧
      (T*T)*dot (y i) (x j)≤K ∧ (T*T)*dot (y i) (y j)≤K)
    (α : Fin a→R) (β : Fin b→R) (hα : ∀ i,0≤α i) (mα : finSum α=1)
    (hβ : ∀ j,0≤β j) (mβ : finSum β=1)
    (hind : AwgnFieldProjection.CoordinateIndependent (physicalAxis x y)) :
    let X := scaledCenter x y T
    let V := physicalAxis x y
    let N := siteProfile X
    let C := K+1
    let A := groupedA X α
    let B := groupedB X β
    let P := 2*C*finSum (fun i=>α i*N (triA i))
    let Q := C*finSum (fun j=>β j*N (triB j))
    let E := K-dot A B
    let SB := finSum (fun j : Fin b=>N (triB j)*N (triB j))
    let SF := finSum (fun l : Fin f=>N (triF l)*N (triF l))
    let W := fun j=>dot (orthogonalResidual V hind A) (orthogonalResidual V hind (X j))
    let U := fun j=>dot A (X j)
    let aa := P*s*s*LA
    let bb := Q*s*s*LB
    let rr := C*s*s*SB
    let ff := P*Q*s*s*SF
    let M := crossReceiverEnvelope aa bb rr ff E
    (∀ i,N (triA i)≤LA*α i)→(∀ j,N (triB j)≤LB*β j)→
    (C*s*s)*finSum (fun i=>N i*N i)≤1/2→
    (0≤aa ∧ 0≤bb ∧ 0≤rr ∧ 0≤ff ∧ 0≤E ∧ 0≤M) ∧
    (∀ j : Fin b,U (triB j)≤K ∧ β j*(K-U (triB j))≤E ∧
       realAbs (β j*(U (triB j)-W (triB j)))≤aa*E+M) ∧
    (∀ j : Fin f,U (triF j)≤K ∧
       realAbs (U (triF j)-W (triF j))≤aa*(K-U (triF j))+(C*N (triF j))*M) := by
  intro X V N C A B P Q E SB SF W U aa bb rr ff M ba bs small
  have s0 : 0≤s := by rw [hs]; exact AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ ht)
  have C1 : 1≤C := by dsimp [C];grind
  have C0 : 0≤C := by grind
  have n1 i : 1≤N i := site_profile_ge_one X i
  have n0 i : 0≤N i := by have H:=n1 i;grind
  have p0 : 0≤P := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (by grind) C0)
    (finSum_nonneg _ (fun i=>AwgnFieldToolkit.mul_nonneg (hα i) (n0 _)))
  have Q1 : 1≤Q := by
    have G := finSum_le β (fun j=>β j*N (triB j)) (fun j=>by
      have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (n1 (triB j)) (hβ j)
      grind)
    rw [mβ] at G
    have L := AwgnFieldToolkit.mul_le_mul_of_nonneg_left G C0
    dsimp [Q]
    grind
  have Q0 : 0≤Q := by grind
  have SB0 : 0≤SB := finSum_nonneg _ (fun j=>AwgnFieldToolkit.mul_nonneg (n0 _) (n0 (triB j)))
  have SF0 : 0≤SF := finSum_nonneg _ (fun j=>AwgnFieldToolkit.mul_nonneg (n0 _) (n0 (triF j)))
  let e := fun j=>finSum (fun i=>α i*(K-dot (X (triA i)) (X (triB j))))
  have e0 j : 0≤e j := finSum_nonneg _ (fun i=>by
    obtain ⟨p,q,u,v⟩ := cap (triA i) (triB j) (triA_ne_triB i j)
    exact AwgnFieldToolkit.mul_nonneg (hα i) (physical_pair_sharp_box x y T K p q u v).1)
  have eq : finSum (fun j=>β j*e j)=E :=
    weighted_centroid_deficit_identity (fun i=>X (triA i)) (fun j=>X (triB j)) α β K mα mβ
  have E0 : 0≤E := by
    rw [←eq]
    exact finSum_nonneg _ (fun j=>AwgnFieldToolkit.mul_nonneg (hβ j) (e0 j))
  have AA : 0≤aa := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg p0 s0) s0) hLA
  have BB : 0≤bb := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg Q0 s0) s0) hLB
  have RR : 0≤rr := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg C0 s0) s0) SB0
  have FF : 0≤ff := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.mul_nonneg p0 Q0) s0) s0) SF0
  have Mb0 : 0≤M := cross_receiver_envelope_nonnegative _ _ _ _ _ AA BB RR FF E0
  have Rw : 0≤2*((s+P*s*s*s*LA)*LB*E+(C*P*s*s*s*SF)*SB) := by
    have S := AwgnFieldToolkit.mul_nonneg s0 AA
    have U := AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.mul_nonneg (show 0≤s+P*s*s*s*LA by dsimp [aa] at S;grind) hLB) E0
    have J := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
        (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg C0 p0) s0) s0) s0) SF0) SB0
    exact AwgnFieldToolkit.mul_nonneg (by grind) (by grind)
  let body := 2*((s+P*s*s*s*LA)*LB*E+(C*P*s*s*s*SF)*SB)
  have base j (ne : ∀ i : Fin a,triA i≠j) : U j≤K ∧
      realAbs (U j-W j)≤aa*(K-U j)+(C*N j)*s*body+P*(C*N j)*s*s*SF := by
    have G := physical_receiver_projection_budget x y T K s LA LB ht hk hs hLA hu cap α β hα mα j ne hind
      ba bs small
    change U j≤K ∧ realAbs (U j-W j)≤aa*(K-U j)+(C*N j)*s*
     (2*((s+P*s*s*s*LA)*LB*(finSum (fun j=>β j*e j))+(C*P*s*s*s*SF)*SB))+
         P*(C*N j)*s*s*SF at G
    rwa [eq] at G
  refine ⟨⟨AA,BB,RR,FF,E0,Mb0⟩,?_,?_⟩
  · intro j
    have G := base (triB j) (fun i=>triA_ne_triB i j)
    have eq2 : e j=K-U (triB j) := by
      have H : (fun i=>α i*(K-dot (X (triA i)) (X (triB j))))=
        (fun i=>K*α i-α i*dot (X (triB j)) (X (triA i))) := by
        funext i
        rw [AwgnFieldProjection.dot_comm (X (triB j))]
        grind
      unfold e
      rw [H,AwgnFieldProjection.finSum_sub,finSum_scale,mα]
      change _=K-dot (coordinates (fun i=>X (triA i)) α) (X (triB j))
      rw [AwgnFieldProjection.dot_comm _ (X (triB j)),AwgnFieldProjection.dot_coordinates]
      grind
    have gj := finite_sum_entry_le (fun i=>β i*e i)
      (fun i=>AwgnFieldToolkit.mul_nonneg (hβ i) (e0 i)) j
    rw [eq,eq2] at gj
    have hj := finite_sum_entry_le (fun i=>β i*N (triB i))
      (fun i=>AwgnFieldToolkit.mul_nonneg (hβ i) (n0 _)) j
    have hj' : β j*(C*N (triB j))≤1*Q := by
      have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hj C0
      dsimp [Q]
      grind
    have S := AwgnFieldToolkit.mul_le_mul_of_nonneg_left G.2 (hβ j)
    rw [←site_abs_mul_nonnegative _ _ (hβ j)] at S
    have Tt : realAbs (β j*(U (triB j)-W (triB j)))≤
        aa*(β j*(K-U (triB j)))+
          (β j*(C*N (triB j)))*s*body+P*(β j*(C*N (triB j)))*s*s*SF := by grind
    have F := receiver_budget_dimensionless (β j*U (triB j)) (β j*W (triB j)) (β j*K) E C s P Q LA LB SB SF
      (β j*(C*N (triB j))) 1 s0 p0 hj' Rw SF0 (by
        have Eq : β j*U (triB j)-β j*W (triB j)=β j*(U (triB j)-W (triB j)) := by grind
        rw [Eq]
        have E : β j*K-β j*U (triB j)=β j*(K-U (triB j)) := by grind
        rw [E]
        exact Tt)
    have Z := AwgnFieldToolkit.mul_le_mul_of_nonneg_left gj AA
    have Eq : β j*U (triB j)-β j*W (triB j)=β j*(U (triB j)-W (triB j)) := by grind
    rw [Eq] at F
    change realAbs (β j*(U (triB j)-W (triB j)))≤aa*(β j*K-β j*U (triB j))+1*M at F
    exact ⟨G.1,gj,by grind⟩
  · intro j
    have ne (i : Fin a) : triA (b:=b) (f:=f) i≠triF j := by
      intro H
      have P := congrArg Fin.val H
      change i.val=a+b+j.val at P
      omega
    have G := base (triF j) ne
    have H := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg C0 (n0 (triF j)))
      (show 0≤Q-1 by grind)
    have Kk : C*N (triF j)≤(C*N (triF j))*Q := by grind
    exact ⟨G.1,receiver_budget_dimensionless _ _ _ _ _ _ _ _ _ _ _ _ _ _ s0 p0 Kk Rw SF0 G.2⟩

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
