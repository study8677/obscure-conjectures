import AWGNMaskedSums
import OrderedFieldOuterTensor

namespace AwgnCompletion
open AwgnFieldProjection (finSum finSum_scale finSum_swap finSum_zero finSum_nonneg
  dot dot_comm dot_self_nonneg tensorDot outer)
local notation "R" => RatCompletion

noncomputable def siteTensorSum {n b d : Nat} (A : Fin n→Fin b→Fin d→R) : Fin b→Fin d→R :=
  fun i j=>finSum (fun k=>A k i j)

theorem dot_sum_right {b n : Nat} (a : Fin b→R) (v : Fin n→Fin b→R) :
    dot a (fun i=>finSum (fun j=>v j i))=finSum (fun j=>dot a (v j)) := by
  unfold dot
  have E : (fun i=>a i*finSum (fun j=>v j i))=(fun i=>finSum (fun j=>a i*v j i)) := by
    funext i
    rw [finSum_scale]
  rw [E,finSum_swap]

theorem tensor_sum_right {n b d : Nat} (A : Fin b→Fin d→R) (B : Fin n→Fin b→Fin d→R) :
    tensorDot A (siteTensorSum B)=finSum (fun j=>tensorDot A (B j)) := by
  unfold tensorDot siteTensorSum
  simp only [dot_sum_right]
  rw [finSum_swap]

theorem tensor_dot_sym {b d : Nat} (a b' : Fin b→Fin d→R) :
    tensorDot a b'=tensorDot b' a := by
  unfold tensorDot
  congr
  funext i
  exact dot_comm _ _

theorem tensor_sum_left {n b d : Nat} (A : Fin n→Fin b→Fin d→R) (B : Fin b→Fin d→R) :
    tensorDot (siteTensorSum A) B=finSum (fun i=>tensorDot (A i) B) := by
  rw [tensor_dot_sym,tensor_sum_right]
  congr
  funext i
  exact tensor_dot_sym _ _

theorem tensor_sum_both {n m b d : Nat} (A : Fin n→Fin b→Fin d→R) (B : Fin m→Fin b→Fin d→R) :
    tensorDot (siteTensorSum A) (siteTensorSum B)=
      finSum (fun i=>finSum (fun j=>tensorDot (A i) (B j))) := by
  simp only [tensor_sum_left,tensor_sum_right]
  exact finSum_swap _

theorem tensor_dot_zero {b d : Nat} (a : Fin b→Fin d→R) :
    tensorDot a (fun _ _=>0)=0 := by
  simp only [tensorDot,AwgnFieldProjection.dot_zero_right,finSum_zero]

theorem tensor_dot_self_nonneg {b d : Nat} (a : Fin b→Fin d→R) : 0≤tensorDot a a :=
  finSum_nonneg _ (fun i=>dot_self_nonneg (a i))

theorem masked_tensor_dot {r b d : Nat} (a i j : Fin r) (x y : Fin b→Fin d→R) :
    mask i a (mask j a (tensorDot x y))=
      tensorDot (fun p q=>mask i a (x p q)) (fun p q=>mask j a (y p q)) := by
  by_cases H : i=a <;> by_cases J : j=a <;>
    simp only [mask,H,J,ite_true,ite_false,tensor_dot_zero]
  rw [tensor_dot_sym,tensor_dot_zero]

theorem cross_tensor_certified {n r b d : Nat} (g : Fin n→Fin r) (T : Fin n→Fin b→Fin d→R)
    (h : ∀ a j,siteTensorSum T a j=0) :
    distinctBucketTotal g (fun i j=>tensorDot (T i) (T j))≤0 := by
  rw [distinct_bucket_from_full,←tensor_sum_both]
  have hT : siteTensorSum T=fun _ _=>0 := funext (fun i=>funext (h i))
  rw [hT,tensor_dot_zero]
  simp only [masked_tensor_dot,←tensor_sum_both]
  have H : 0≤finSum (fun a=>tensorDot
       (siteTensorSum (fun i p q=>mask (g i) a (T i p q)))
       (siteTensorSum (fun i p q=>mask (g i) a (T i p q)))) :=
    finSum_nonneg _ (fun a=>tensor_dot_self_nonneg _)
  grind

theorem cross_weighted_score_certified {n r b d : Nat} (g : Fin n→Fin r)
    (G : Fin n→Fin b→R) (y : Fin n→Fin d→R)
    (h : ∀ a j,finSum (fun i=>G i a*y i j)=0) :
    0≤distinctBucketTotal g (fun i j=> -(dot (G i) (G j))*dot (y i) (y j)) := by
  have H := cross_tensor_certified g (fun i=>outer (G i) (y i)) h
  simp only [AwgnFieldProjection.outer_dot] at H
  have E : distinctBucketTotal g (fun i j=> -(dot (G i) (G j))*dot (y i) (y j))=
      -(distinctBucketTotal g (fun i j=>dot (G i) (G j)*dot (y i) (y j))) := by
    unfold distinctBucketTotal
    have J : ∀ i, finSum (fun j=>if g i=g j then 0 else -(dot (G i) (G j))*dot (y i) (y j)) =
        (-1:R)*finSum (fun j=>if g i=g j then 0 else dot (G i) (G j)*dot (y i) (y j)) := by
      intro i
      rw [←finSum_scale]
      congr
      funext j
      split <;> grind
    simp only [J,finSum_scale]
    grind
  rw [E]
  grind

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
