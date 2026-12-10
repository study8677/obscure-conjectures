import AWGNPhysicalFourRaySide
import AWGNFourRayPairSwap

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_scale finSum_succ finSum_zero_size finSum_nonneg finSum_le)

theorem weighted_scaled_profiles_vanish {m r : Nat}
    (N : Nat→Fin m→R) (s : Nat→R) (α : Nat→Fin r→R) (i : Fin r→Fin m)
    (hs : ∀ t,0≤s t) (hN : ∀ t j,0≤N t j)
    (ha : ∀ t j,0≤α t j) (hm : ∀ t,finSum (α t)=1)
    (shr : ∀ j,RealConverges (fun t=>s t*N t j) 0) :
    RealConverges (fun t=>s t*finSum (fun j=>α t j*N t (i j))) 0 := by
  let b := fun t=>finSum (fun j=>s t*N t (i j))
  have hb : RealConverges b 0 := by
    have B := limit_finSum (fun t j=>s t*N t (i j)) (fun _=>0) (fun j=>shr (i j))
    rwa [AwgnFieldProjection.finSum_zero] at B
  have box t : 0≤s t*finSum (fun j=>α t j*N t (i j)) ∧
      s t*finSum (fun j=>α t j*N t (i j))≤b t := by
    constructor
    · exact AwgnFieldToolkit.mul_nonneg (hs t) (finSum_nonneg _ (fun j=>AwgnFieldToolkit.mul_nonneg (ha t j) (hN t _)))
    · rw [←finSum_scale]
      apply finSum_le
      intro j
      have A := finite_sum_entry_le _ (ha t) j
      rw [hm t] at A
      have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_right A (AwgnFieldToolkit.mul_nonneg (hs t) (hN t (i j)))
      grind
  intro ε he
  obtain ⟨J,H⟩ := hb ε he
  exact ⟨J,fun t ht=>by have G:=(H t ht).1; have B:=box t;grind⟩

theorem scaled_profile_square_sum_vanishes {m r : Nat}
    (N : Nat→Fin m→R) (s : Nat→R) (i : Fin r→Fin m) (C : R)
    (shr : ∀ j,RealConverges (fun t=>s t*N t j) 0) :
    RealConverges (fun t=>C*s t*s t*finSum (fun j=>N t (i j)*N t (i j))) 0 := by
  have P := limit_finSum (fun t j=>(s t*N t (i j))*(s t*N t (i j))) (fun _=>(0:R)*0)
    (fun j=>limit_mul _ _ _ _ (shr (i j)) (shr (i j)))
  have Q := limit_mul _ _ _ _ (limit_const C) P
  simp only [AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.mul_zero] at Q
  have E : (fun t=>C*finSum (fun j=>(s t*N t (i j))*(s t*N t (i j))))=
      (fun t=>C*s t*s t*finSum (fun j=>N t (i j)*N t (i j))) := by
    funext t
    have F : (fun j=>(s t*N t (i j))*(s t*N t (i j)))=(fun j=>(s t*s t)*(N t (i j)*N t (i j))) := by
      funext j;grind
    rw [F,finSum_scale]
    grind
  rwa [E] at Q

theorem mixed_two_scaled_profiles_product_vanishes {m a b : Nat}
    (N : Nat→Fin m→R) (s : Nat→R)
    (α : Nat→Fin a→R) (β : Nat→Fin b→R) (ia : Fin a→Fin m) (ib : Fin b→Fin m)
    (r : Fin m) (C z : R)
    (hs : ∀ t,0≤s t) (hN : ∀ t j,0≤N t j)
    (ha : ∀ t i,0≤α t i) (ma : ∀ t,finSum (α t)=1)
    (hb : ∀ t i,0≤β t i) (mb : ∀ t,finSum (β t)=1)
    (shr : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (hNf : RealConverges (fun t=>N t r) z) :
    RealConverges (fun t=>(2*C*finSum (fun i=>α t i*N t (ia i)))*
      (C*finSum (fun j=>β t j*N t (ib j)))*s t*s t*
      finSum (fun _ : Fin 1=>N t r*N t r)) 0 := by
  have A := weighted_scaled_profiles_vanish N s α ia hs hN ha ma shr
  have B := weighted_scaled_profiles_vanish N s β ib hs hN hb mb shr
  have F := limit_mul _ _ _ _ hNf hNf
  have H := limit_mul _ _ _ _ (limit_mul _ _ _ _
    (limit_mul _ _ _ _ (limit_const (2*C)) A) (limit_mul _ _ _ _ (limit_const C) B)) F
  have E : (fun t=>((2*C)*(s t*finSum (fun i=>α t i*N t (ia i))))*
      (C*(s t*finSum (fun j=>β t j*N t (ib j))))*(N t r*N t r))=
      (fun t=>(2*C*finSum (fun i=>α t i*N t (ia i)))*
        (C*finSum (fun j=>β t j*N t (ib j)))*s t*s t*
        finSum (fun _ : Fin 1=>N t r*N t r)) := by
    funext t
    rw [finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero]
    grind
  rw [E,show (2*C*0)*(C*0)*(z*z)=0 by grind] at H
  exact H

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
