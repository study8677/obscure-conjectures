import AWGNOwnedGeometricFiniteProjection
import AWGNOwnedFrameReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm finSum coordinates CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg)

/-- Apply the owner-aware correction without any externally supplied
permutation. Source and target are disjoint lists of centroid blocks. -/
theorem physical_owned_finite_projection_bound {m d n a b : Nat}
    (W : Fin n→Fin d→R) (hW : CoordinateIndependent W)
    (owner : Fin n→CentroidBlock m) (z : CentroidBlock m→Fin d→R)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m)
    (disj : ∀ i j,A i≠B j)
    (α : Fin a→R) (β : Fin b→R) (Rcv : CentroidBlock m)
    (LA LB K s g h w : R)
    (s0 : 0≤s) (g0 : 0≤g) (h0 : 0≤h) (w0 : 0≤w) (a0 : 0≤LA) (b0 : 0≤LB)
    (α0 : ∀ i,0≤α i) (β0 : ∀ j,0≤β j)
    (xb : ∀ i,centroidRawProfile (z (A i))≤LA*α i)
    (yb : ∀ j,centroidRawProfile (z (B j))≤LB*β j)
    (upper : ∀ i j,dot (z (A i)) (z (B j))≤K)
    (gsharp : ∀ i j,owner i≠owner j→realAbs (axisDefect W i j)≤g*(K-dot (z (owner i)) (z (owner j))))
    (xsharp : ∀ i j,owner j≠A i→realAbs (dot (W j) (z (A i)))≤s*(K-dot (z (owner j)) (z (A i))))
    (fsharp : ∀ i,owner i≠Rcv→realAbs (dot (W i) (z Rcv))≤s*(K-dot (z (owner i)) (z Rcv)))
    (fne : ∀ i,A i≠Rcv) (fcap : ∀ i,dot (z (A i)) (z Rcv)≤K)
    (gcoarse : ∀ i j,realAbs (axisDefect W i j)≤h*centroidRawProfile (z (owner i))*centroidRawProfile (z (owner j)))
    (xcoarse : ∀ i j,realAbs (dot (z (A i)) (W j))≤w*centroidRawProfile (z (A i))*centroidRawProfile (z (owner j)))
    (fcoarse : ∀ j,realAbs (dot (z Rcv) (W j))≤w*centroidRawProfile (z Rcv)*centroidRawProfile (z (owner j)))
    (small : h*finSum (fun i=>centroidRawProfile (z (owner i))*centroidRawProfile (z (owner i)))≤1/2) :
    ∃ (u v f : Nat) (p : Fin ((u+v)+f)→Fin n), ((u+v)+f)=n ∧
    (∀ j : Fin v,∃ i,owner (p (triB j))=B i) ∧
    (∀ j : Fin f,(∀ i,owner (p (triF j))≠A i) ∧ (∀ i,owner (p (triF j))≠B i)) ∧
    let X := fun i=>z (A i)
    let Y := fun j=>z (B j)
    let U := coordinates X α
    let V := z Rcv
    let NP := fun j=>centroidRawProfile (z (owner (p j)))
    let P := 2*(w*finSum (fun i=>α i*centroidRawProfile (X i)))
    let Q := w*centroidRawProfile (z Rcv)
    let D := fun i j=>K-dot (X i) (Y j)
    let gapF := finSum (fun i=>α i*(K-dot (X i) (z Rcv)))
    let gap := finSum (fun j=>β j*finSum (fun i=>α i*D i j))
    let SB := finSum (fun j=>NP (triB j)*NP (triB j))
    let SF := finSum (fun j=>NP (triF j)*NP (triF j))
    realAbs (dot U V-dot (orthogonalResidual W hW U) (orthogonalResidual W hW V))≤
      (s*P)*((u:R)*LA)*gapF+
      2*Q*((s+(g*P)*((u:R)*LA))*((v:R)*LB)*gap+(h*P*SF)*SB)+P*Q*SF := by
  classical
  let SA := fun j=>decide (∃ i,owner j=A i)
  let SB := fun j=>decide (∃ i,owner j=B i)
  obtain ⟨u,v,f,p,q,eq,hp,hq,ha,hb,hf⟩ := finite_row_owners_three_groups SA SB
  obtain ⟨hpW,same⟩ := orthogonal_residual_reindex_size eq W p q hp hq hW
  let F := fun i=>W (p i)
  have ra i : ∃ k,owner (p (triA i))=A k := by simpa only [SA,decide_eq_true_eq] using ha i
  have rb j : ∃ k,owner (p (triB j))=B k := by simpa only [SB,decide_eq_true_eq] using (hb j).2
  let ρ := fun i=>Classical.choose (ra i)
  let σ := fun j=>Classical.choose (rb j)
  have ea i : owner (p (triA i))=A (ρ i) := Classical.choose_spec (ra i)
  have eb j : owner (p (triB j))=B (σ j) := Classical.choose_spec (rb j)
  have fa (j : Fin f) (i : Fin a) : owner (p (triF j))≠A i := by
    have J := (hf j).1
    simp only [SA,decide_eq_false_iff_not] at J
    exact fun e=>J ⟨i,e⟩
  have fb (j : Fin f) (i : Fin b) : owner (p (triF j))≠B i := by
    have J := (hf j).2
    simp only [SB,decide_eq_false_iff_not] at J
    exact fun e=>J ⟨i,e⟩
  let N := fun i=>centroidRawProfile (z (owner i))
  let Np := fun i=>N (p i)
  have re i j : axisDefect F i j=axisDefect W (p i) (p j) := by
    by_cases e : i=j
    · subst j
      simp [axisDefect,F]
    · have ne : p i≠p j := fun E=>e ((hp i).symm.trans ((congrArg q E).trans (hp j)))
      simp [axisDefect,F,e,ne]
  have sum : finSum (fun i=>Np i*Np i)=finSum (fun i=>N i*N i) := by
    subst n
    exact fin_sum_reindex p q hp hq (fun i=>N i*N i)
  let X := fun i=>z (A i)
  let Y := fun j=>z (B j)
  let D := fun i j=>K-dot (X i) (Y j)
  have DT i j : 0≤D i j := by have U := upper i j; dsimp [D,X,Y];grind only
  have da i j : realAbs (dot (X i) (F (triB j)))≤s*D i (σ j) := by
    have Q := xsharp i (p (triB j)) (fun E=>disj i (σ j) (E.symm.trans (eb j)))
    rw [eb] at Q
    rw [dot_comm (W (p (triB j))) (z (A i)),dot_comm (z (B (σ j))) (z (A i))] at Q
    exact Q
  let Df := fun i=>K-dot (X i) (z Rcv)
  have df i : 0≤Df i := by have H := fcap i; dsimp [Df,X];grind only
  have db i : realAbs (dot (z Rcv) (F (triA i)))≤s*Df (ρ i) := by
    have Q := fsharp (p (triA i)) (fun E=>fne (ρ i) ((ea i).symm.trans E))
    rw [ea,dot_comm (W (p (triA i)))] at Q
    exact Q
  have gh i j : realAbs (axisDefect F (triB j) (triA i))≤g*D (ρ i) (σ j) := by
    rw [re]
    have Q := gsharp (p (triB j)) (p (triA i))
      (fun E=>disj (ρ i) (σ j) ((ea i).symm.trans (E.symm.trans (eb j))))
    rw [eb,ea,dot_comm] at Q
    exact Q
  have smallp : h*finSum (fun j=>Np j*Np j)≤1/2 := by rwa [sum]
  have corr := owned_geometric_finite_projection F hpW X (z Rcv) ρ σ Np
    (fun i=>centroidRawProfile (X i)) (centroidRawProfile (z Rcv)) α β D Df
    s g h w LA LB s0 g0 h0 w0 a0 b0 (fun _=>centroid_raw_profile_nonneg _)
    (fun _=>centroid_raw_profile_nonneg _) (centroid_raw_profile_nonneg _)
    α0 β0 DT df (fun i=>by dsimp [Np,N]; rw [ea]; exact xb _) (fun j=>by dsimp [Np,N]; rw [eb]; exact yb _)
    smallp (fun i j=>by rw [re]; exact gcoarse (p i) (p j))
    (fun i j=>xcoarse i (p j)) (fun j=>fcoarse (p j)) da db gh
  refine ⟨u,v,f,p,eq,rb,fun i=>⟨fa i,fb i⟩,?_⟩
  dsimp only at corr ⊢
  rw [same,same] at corr
  exact corr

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
