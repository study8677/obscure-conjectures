import AWGNTagMass

namespace AwgnCompletion
open AwgnFieldProjection (finSum finSum_add finSum_sub finSum_succ finSum_single finSum_swap
  finSum_scale finSum_zero finSum_nonneg)
local notation "R" => RatCompletion

noncomputable def mask {a : Type} [DecidableEq a] (j k : a) (x : R) : R :=
  if j=k then x else 0

theorem mask_sub {a : Type} [DecidableEq a] (i j : a) (x y : R) :
    mask i j (x-y)=mask i j x-mask i j y := by
  by_cases h : i=j <;> simp [mask,h] <;> grind

theorem mask_mul {a : Type} [DecidableEq a] (i j : a) (x y : R) :
    mask i j (x*y)=x*mask i j y := by
  by_cases h : i=j <;> simp [mask,h,AwgnFieldToolkit.mul_zero]

theorem mask_mul_left {a : Type} [DecidableEq a] (i j : a) (x y : R) :
    mask i j (x*y)=mask i j x*y := by
  by_cases h : i=j <;> simp [mask,h,AwgnFieldToolkit.zero_mul]

theorem mask_zero {a : Type} [DecidableEq a] (i j : a) : mask i j 0=0 := by
  by_cases h : i=j <;> simp [mask,h]

theorem sum_mask {a : Type} [DecidableEq a] {n : Nat} (i j : a) (f : Fin n→R) :
    finSum (fun k=>mask i j (f k))=mask i j (finSum f) := by
  by_cases h : i=j <;> simp [mask,h,finSum_zero]

theorem mask_one_bucket {r : Nat} (i : Fin r) (x : R) :
    finSum (fun j=>mask i j x)=x := by
  have E : (fun j=>mask i j x)=(fun j=>if j=i then x else 0) := by
    funext j
    by_cases h : j=i
    · subst j
      simp [mask]
    · simp [mask,h,Ne.symm h]
  rw [E,finSum_single]

theorem mask_same_in_buckets {r : Nat} (i j : Fin r) (x : R) :
    finSum (fun k=>mask i k (mask j k x))=mask i j x := by
  by_cases h : i=j
  · subst j
    have E : (fun k=>mask i k (mask i k x))=(fun k=>mask i k x) := by
      funext k
      by_cases e : i=k <;> simp [mask,e]
    rw [E,mask_one_bucket]
    simp [mask]
  · have E : (fun k=>mask i k (mask j k x))=(fun _=>0) := by
      funext k
      by_cases a : i=k <;> by_cases b : j=k <;> simp_all [mask]
    rw [E,finSum_zero]
    simp [mask,h]

theorem bucket_total {n r : Nat} (g : Fin n→Fin r) (v : Fin n→R) :
    finSum (fun a=>finSum (fun i=>mask (g i) a (v i)))=finSum v := by
  rw [finSum_swap]
  congr
  funext i
  exact mask_one_bucket (g i) (v i)

theorem same_bucket_pair_total {n r : Nat} (g : Fin n→Fin r) (v : Fin n→Fin n→R) :
    finSum (fun a=>finSum (fun i=>finSum (fun j=>mask (g i) a (mask (g j) a (v i j)))))=
    finSum (fun i=>finSum (fun j=>mask (g i) (g j) (v i j))) := by
  rw [finSum_swap]
  congr
  funext i
  rw [finSum_swap]
  congr
  funext j
  exact mask_same_in_buckets (g i) (g j) (v i j)

noncomputable def distinctBucketTotal {n r : Nat} (g : Fin n→Fin r)
    (v : Fin n→Fin n→R) : R :=
  finSum (fun i=>finSum (fun j=>if g i=g j then 0 else v i j))

theorem distinct_bucket_from_full {n r : Nat} (g : Fin n→Fin r) (v : Fin n→Fin n→R) :
    distinctBucketTotal g v=finSum (fun i=>finSum (v i)) -
      finSum (fun a=>finSum (fun i=>finSum (fun j=>mask (g i) a (mask (g j) a (v i j))))) := by
  rw [same_bucket_pair_total,←finSum_sub]
  unfold distinctBucketTotal
  congr
  funext i
  rw [←finSum_sub]
  congr
  funext j
  by_cases e : g i=g j <;> simp [mask,e] <;> grind

theorem product_sum {n m : Nat} (a : Fin n→R) (b : Fin m→R) :
    finSum (fun i=>finSum (fun j=>a i*b j))=finSum a*finSum b := by
  have E : (fun i=>finSum (fun j=>a i*b j))=(fun i=>finSum b*a i) := by
    funext i
    rw [finSum_scale,AwgnFieldToolkit.mul_comm]
  rw [E,finSum_scale,AwgnFieldToolkit.mul_comm]

theorem double_mask_product {a : Type} [DecidableEq a] (i j k : a) (x y : R) :
    mask i k (mask j k (x*y))=mask i k x*mask j k y := by
  by_cases e : i=k <;> by_cases f : j=k <;> simp [mask,e,f,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.mul_zero]

theorem distinct_bucket_unit_mass {n r : Nat} (g : Fin n→Fin r) (q : Fin n→R)
    (h : ∀ a,finSum (fun i=>mask (g i) a (q i))=1) :
    distinctBucketTotal g (fun i j=>q i*q j)=(r:R)*(r:R)-(r:R) := by
  have hAll : finSum q=(r:R) := by
    rw [←bucket_total g q]
    simp only [h,finSum_const_real]
    grind
  rw [distinct_bucket_from_full,product_sum,hAll]
  have e a : finSum (fun i=>finSum (fun j=>mask (g i) a (mask (g j) a (q i*q j))))=1 := by
    simp only [double_mask_product]
    rw [product_sum,h]
    grind
  simp only [e,finSum_const_real]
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
