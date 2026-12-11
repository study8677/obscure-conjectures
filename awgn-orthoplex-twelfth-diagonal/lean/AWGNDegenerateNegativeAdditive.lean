import AWGNDegenerateReceiverLimitBudgets

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem degenerate_negative_additive_vanishes
    (P s LA n SF Nr D θ : Nat→R) (C c L M vF vr : R)
    (hc : 0≤c) (hC : 0≤C) (hL : 0≤L)
    (P0 : ∀ t,0≤P t) (s0 : ∀ t,0≤s t) (a0 : ∀ t,0≤LA t) (n0 : ∀ t,0≤n t)
    (f0 : ∀ t,0≤SF t) (r0 : ∀ t,0≤Nr t) (D0 : ∀ t,0≤D t)
    (θbox : ∀ t,0≤θ t ∧ θ t≤1) (hD : ∀ t,D t≤M*n t)
    (hs : RealConverges s 0) (hp : RealConverges (fun t=>P t*s t) 0)
    (ha : RealConverges (fun t=>P t*s t*s t*LA t) 0)
    (hn : RealConverges (fun t=>s t*n t) 0)
    (hf : RealConverges SF vF) (hr : RealConverges Nr vr) :
    RealConverges (fun t=>
      (2*(s t+P t*s t*s t*s t*LA t)*L+θ t*(2*(C*P t*s t*s t*s t*SF t)*n t))*s t*D t+
      ((1+c)*θ t*P t)*(C*Nr t)*s t*s t*SF t) 0 := by
  let A := fun t=>2*(s t+P t*s t*s t*s t*LA t)*L
  let B := fun t=>2*(C*P t*s t*s t*s t*SF t)*n t
  let F := fun t=>((1+c)*P t)*(C*Nr t)*s t*s t*SF t
  let Rr := fun t=>(A t+θ t*B t)*s t*D t+θ t*F t
  let upper := fun t=>(A t+B t)*s t*(M*n t)+F t
  have G0 t : 0≤A t ∧ 0≤B t ∧ 0≤F t := by
    have m1 := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (P0 t) (s0 t)) (s0 t)) (s0 t)) (a0 t)
    have m2 := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (show 0≤(2:R) by grind)
      (show 0≤s t+P t*s t*s t*s t*LA t by have H:=s0 t;grind)) hL
    have m3 := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (show 0≤(2:R) by grind)
      (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
        (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg hC (P0 t)) (s0 t)) (s0 t)) (s0 t)) (f0 t))) (n0 t)
    have m4 := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
        (AwgnFieldToolkit.mul_nonneg (show 0≤1+c by grind) (P0 t))
        (AwgnFieldToolkit.mul_nonneg hC (r0 t))) (s0 t)) (s0 t)) (f0 t)
    exact ⟨m2,m3,m4⟩
  have E0 t : 0≤Rr t := by
    have g := G0 t
    have J := AwgnFieldToolkit.mul_nonneg (θbox t).1 g.2.1
    have K := AwgnFieldToolkit.mul_nonneg (θbox t).1 g.2.2
    have H := AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.mul_nonneg (show 0≤A t+θ t*B t by grind) (s0 t)) (D0 t)
    dsimp [Rr]
    grind
  have EU t : Rr t≤upper t := by
    have g := G0 t
    have τ := θbox t
    have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_right τ.2 g.2.1
    have K := AwgnFieldToolkit.mul_le_mul_of_nonneg_right τ.2 g.2.2
    have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_right
      (show A t+θ t*B t≤A t+B t by grind) (AwgnFieldToolkit.mul_nonneg (s0 t) (D0 t))
    have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (hD t)
      (AwgnFieldToolkit.mul_nonneg (show 0≤A t+B t by grind) (s0 t))
    dsimp [Rr,upper]
    grind
  have Av : RealConverges (fun t=>A t*s t*(M*n t)) 0 := by
    have U := limit_mul _ _ _ _ (limit_const (2*L*M))
      (limit_mul _ _ _ _ (limit_mul _ _ _ _ hs (limit_add _ _ _ _ (limit_const (1:R)) ha)) hn)
    have e : (fun t=>2*L*M*((s t*(1+P t*s t*s t*LA t))*(s t*n t)))=
        (fun t=>A t*s t*(M*n t)) := by
      funext t
      dsimp [A]
      grind
    rwa [e,show 2*L*M*((0*(1+0))*0)=0 by grind] at U
  have Bv : RealConverges (fun t=>B t*s t*(M*n t)) 0 := by
    have U := limit_mul _ _ _ _ (limit_const (2*C*M))
      (limit_mul _ _ _ _ (limit_mul _ _ _ _ (limit_mul _ _ _ _ hp hs) (limit_mul _ _ _ _ hn hn)) hf)
    have e : (fun t=>2*C*M*((((P t*s t)*s t)*((s t*n t)*(s t*n t)))*SF t))=
        (fun t=>B t*s t*(M*n t)) := by
      funext t
      dsimp [B]
      grind
    rwa [e,show 2*C*M*(((0*0)*(0*0))*vF)=0 by grind] at U
  have Fv : RealConverges F 0 := by
    have U := limit_mul _ _ _ _ (limit_const ((1+c)*C))
      (limit_mul _ _ _ _ (limit_mul _ _ _ _ (limit_mul _ _ _ _ hp hs) hr) hf)
    have e : (fun t=>((1+c)*C)*((((P t*s t)*s t)*Nr t)*SF t))=F := by
      funext t
      dsimp [F]
      grind
    rwa [e,show ((1+c)*C)*(((0*0)*vr)*vF)=0 by grind] at U
  have UL : RealConverges upper 0 := by
    have G := limit_add _ _ _ _ (limit_add _ _ _ _ Av Bv) Fv
    have E : (fun t=>A t*s t*(M*n t)+B t*s t*(M*n t)+F t)=upper := by
      funext t
      dsimp [upper]
      grind
    rwa [E,show (0:R)+0+0=0 by grind] at G
  have ans := nonnegative_squeeze_zero Rr upper UL E0 EU
  have e : Rr = (fun t=>
      (2*(s t+P t*s t*s t*s t*LA t)*L+θ t*(2*(C*P t*s t*s t*s t*SF t)*n t))*s t*D t+
      ((1+c)*θ t*P t)*(C*Nr t)*s t*s t*SF t) := by
    funext t
    dsimp [Rr,A,B,F]
    grind
  rwa [e] at ans

theorem degenerate_negative_additive_from_scaled_deficit
    (P s LA n SF Nr D θ : Nat→R) (C c L vF vr : R)
    (θbox : ∀ t,0≤θ t ∧ θ t≤1)
    (hs : RealConverges s 0) (hp : RealConverges (fun t=>P t*s t) 0)
    (ha : RealConverges (fun t=>P t*s t*s t*LA t) 0)
    (hn : RealConverges (fun t=>s t*n t) 0)
    (hf : RealConverges SF vF) (hr : RealConverges Nr vr)
    (hd : RealConverges (fun t=>s t*D t) 0) :
    RealConverges (fun t=>
      (2*(s t+P t*s t*s t*s t*LA t)*L+θ t*(2*(C*P t*s t*s t*s t*SF t)*n t))*s t*D t+
      ((1+c)*θ t*P t)*(C*Nr t)*s t*s t*SF t) 0 := by
  have box : ∃ N,∀ t,N≤t→realAbs (θ t)≤1 := by
    refine ⟨0,fun t _=>?_⟩
    unfold realAbs
    simp only [(θbox t).1,ite_true]
    exact (θbox t).2
  have A := limit_mul _ _ _ _ (limit_const (2*L))
    (limit_mul _ _ _ _ hs (limit_add _ _ _ _ (limit_const (1:R)) ha))
  have B := limit_mul _ _ _ _ (limit_const (2*C))
    (limit_mul _ _ _ _ (limit_mul _ _ _ _ (limit_mul _ _ _ _ hp hn) hs) hf)
  have F := limit_mul _ _ _ _ (limit_const ((1+c)*C))
    (limit_mul _ _ _ _ (limit_mul _ _ _ _ (limit_mul _ _ _ _ hp hs) hr) hf)
  rw [show 2*L*(0*(1+0))=0 by grind] at A
  rw [show 2*C*(((0*0)*0)*vF)=0 by grind] at B
  rw [show (1+c)*C*(((0*0)*vr)*vF)=0 by grind] at F
  have Bl := bounded_factor_times_vanishing _ _ 1 B box
  have Fl := bounded_factor_times_vanishing _ _ 1 F box
  have G := limit_add _ _ _ _ (limit_mul _ _ _ _ (limit_add _ _ _ _ A Bl) hd) Fl
  have eq : (fun t=>
      ((2*L*(s t*(1+P t*s t*s t*LA t)))+
        (2*C*((((P t*s t)*(s t*n t))*s t)*SF t))*θ t)*(s t*D t)+
       (((1+c)*C)*((((P t*s t)*s t)*Nr t)*SF t))*θ t)=
      (fun t=>(2*(s t+P t*s t*s t*s t*LA t)*L+θ t*(2*(C*P t*s t*s t*s t*SF t)*n t))*s t*D t+
      ((1+c)*θ t*P t)*(C*Nr t)*s t*s t*SF t) := by
    funext t
    grind
  rwa [eq,show ((0:R)+0)*0+0=0 by grind] at G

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
