import Mathlib
import Conjectures.Goldbach.B13BoundedStepProductSaving
import Conjectures.Cuts.Task200cb2ac309d434301f1b1c2
import Conjectures.Cuts.Taskaff37cc2582121318628cf4b
import Conjectures.Goldbach.FareyInitialSieveLower
import Conjectures.Goldbach.FrontierNoSiegelZero
import Conjectures.Goldbach.UnconditionalMinorFiveSixths
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Goldbach.CentralPrimeAlmostPrimeSeven

namespace Conjectures.Goldbach.ChenCubicResidueSummands

open scoped Classical

noncomputable section

def Chen (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2

def Compatible (n : ℕ) : Prop :=
  ∃ a b : ℕ, a < 91 ∧ b < 91 ∧ (a * (a + 2) * b * (b + 2)).Coprime 91 ∧
    Nat.mod (a + b) 91 = Nat.mod n 91 ∧
    (∃ u : ℕ, Nat.mod (u ^ 3) 7 = Nat.mod a 7) ∧
    (∃ v : ℕ, Nat.mod (v ^ 3) 13 = Nat.mod b 13)

def Represented (n : ℕ) : Prop :=
  ∃ p q : ℕ, Chen p ∧ Chen q ∧ p + q = n ∧
    (∃ u : ℕ, Nat.mod (u ^ 3) 7 = Nat.mod p 7) ∧
    (∃ v : ℕ, Nat.mod (v ^ 3) 13 = Nat.mod q 13)

/-- One quality parameter excludes quadratic real zeros at every conductor below
the chosen level. The lower endpoint of the zero interval is included. -/
theorem no_quadratic_exceptional_zero :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ P : ℝ, 3 ≤ P →
      ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ P → ∀ χ : DirichletCharacter ℂ q, χ^2 = 1 →
      ∀ β : ℝ, 1-κ/Real.log P ≤ β → β < 1 → χ.LFunction (β:ℂ) ≠ 0 := by
  obtain ⟨c,hc,h⟩ := Conjectures.Goldbach.FrontierNoSiegelZero
  let κ := min (c/4) (1/2)
  have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκc : κ ≤ c/4 := min_le_left _ _
  refine ⟨κ,hκ,(min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro P hP q _ hq χ hχ β hβ hβ'
  have hlog : 0 < Real.log P := Real.log_pos (by linarith)
  have hqlog : 0 < Real.log ((q:ℝ)+2) := Real.log_pos (by linarith [(Nat.cast_nonneg (α:=ℝ) q)])
  have hle : Real.log ((q:ℝ)+2) ≤ 2*Real.log P := by
    calc
      _ ≤ Real.log (P^2) := Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (P-2)])
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlt : κ/Real.log P < c/Real.log ((q:ℝ)+2) := by
    apply (div_lt_div_iff₀ hlog hqlog).mpr
    calc
      _ ≤ κ*(2*Real.log P) := mul_le_mul_of_nonneg_left hle hκ.le
      _ < _ := by nlinarith [mul_pos (by linarith : 0 < c-2*κ) hlog]
  exact h q χ β hχ (by linarith) hβ'

def convolution (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n, f t.1 * g t.2

private theorem convolution_comm (f g : ℕ → ℝ) (n : ℕ) :
    convolution f g n = convolution g f n := by
  simpa only [convolution, Prod.swap, mul_comm] using
    (Finset.Nat.sum_antidiagonal_swap (n := n) (f := fun t => g t.1 * f t.2))

def Cube (d : ℕ) (r : ZMod d) : Prop := ∃ u : ℕ, ((u ^ 3 : ℕ) : ZMod d) = r

/-- Residues of one summand for which all four linear forms avoid the local prime. -/
def unitClasses (d : ℕ) [NeZero d] (r : ZMod d) : Finset (ZMod d) :=
  Finset.univ.filter fun x => x != 0 && x + 2 != 0 && r - x != 0 && r - x + 2 != 0

def cubicUnitClasses (d : ℕ) [NeZero d] (r : ZMod d) : Finset (ZMod d) :=
  (unitClasses d r).filter fun x => x ∈ Finset.univ.image (fun t : ZMod d => t ^ 3)

theorem mem_cubicUnitClasses {d : ℕ} [NeZero d] {r x : ZMod d} :
    x ∈ cubicUnitClasses d r ↔ x ∈ unitClasses d r ∧ Cube d x := by
  rw [cubicUnitClasses, Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h
    exact ⟨t.val, by simpa only [Nat.cast_pow, ZMod.natCast_zmod_val] using ht⟩
  · rintro ⟨t, ht⟩
    exact Finset.mem_image.mpr ⟨(t : ZMod d), Finset.mem_univ _, by simpa using ht⟩

/-- The two coordinates of a left summand are its class modulo seven and its
partner's class modulo thirteen. Together they determine its class modulo ninety-one. -/
def localCoordinates (n : ℕ) : ZMod 91 ≃ ZMod 7 × ZMod 13 :=
  (ZMod.chineseRemainder (show Nat.Coprime 7 13 by decide)).toEquiv.trans
    ((Equiv.refl (ZMod 7)).prodCongr (Equiv.subLeft (n : ZMod 13)))

def pairedResidues (n : ℕ) (A : Finset (ZMod 7)) (B : Finset (ZMod 13)) : Finset (ZMod 91) :=
  (A ×ˢ B).map (localCoordinates n).symm.toEmbedding

theorem mem_pairedResidues {n : ℕ} {A : Finset (ZMod 7)} {B : Finset (ZMod 13)} {x : ZMod 91} :
    x ∈ pairedResidues n A B ↔ (localCoordinates n x).1 ∈ A ∧ (localCoordinates n x).2 ∈ B := by
  simp only [pairedResidues, Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_product]

def unitResidues (n : ℕ) := pairedResidues n (unitClasses 7 n) (unitClasses 13 n)
def cubicResidues (n : ℕ) := pairedResidues n (cubicUnitClasses 7 n) (cubicUnitClasses 13 n)

private theorem localCoordinates_sum (p q : ℕ) :
    localCoordinates (p + q) (p : ZMod 91) = ((p : ZMod 7), (q : ZMod 13)) := by
  simp [localCoordinates, Prod.map, Equiv.subLeft_apply]

private theorem mem_unitClasses_sum (d : ℕ) [Fact d.Prime] (p q : ℕ) :
    (p : ZMod d) ∈ unitClasses d (p + q) ↔ (p * (p + 2) * q * (q + 2)).Coprime d := by
  rw [← ZMod.isUnit_iff_coprime, isUnit_iff_ne_zero]
  simp [unitClasses, and_assoc]

theorem mem_unitResidues_sum (p q : ℕ) :
    (p : ZMod 91) ∈ unitResidues (p + q) ↔ (p * (p + 2) * q * (q + 2)).Coprime 91 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [unitResidues, mem_pairedResidues, localCoordinates_sum]
  simp only [Nat.cast_add]
  change (p : ZMod 7) ∈ unitClasses 7 (p + q) ∧ (q : ZMod 13) ∈ unitClasses 13 (p + q) ↔
    (p * (p + 2) * q * (q + 2)).Coprime (7 * 13)
  rw [mem_unitClasses_sum, add_comm (p : ZMod 13) q, mem_unitClasses_sum,
    Nat.coprime_mul_iff_right]
  rw [show q * (q + 2) * p * (p + 2) = p * (p + 2) * q * (q + 2) by ring]

theorem mem_cubicResidues_sum (p q : ℕ) :
    (p : ZMod 91) ∈ cubicResidues (p + q) ↔
    (p * (p + 2) * q * (q + 2)).Coprime 91 ∧
      (∃ u : ℕ, Nat.mod (u ^ 3) 7 = Nat.mod p 7) ∧
      (∃ v : ℕ, Nat.mod (v ^ 3) 13 = Nat.mod q 13) := by
  rw [← mem_unitResidues_sum, cubicResidues, unitResidues, mem_pairedResidues,
    mem_pairedResidues, localCoordinates_sum, mem_cubicUnitClasses, mem_cubicUnitClasses]
  simp only [Cube, ZMod.natCast_eq_natCast_iff']
  tauto

private theorem density_seven : ∀ r : ZMod 7, r ≠ 6 →
    1 ≤ (cubicUnitClasses 7 r).card ∧ (unitClasses 7 r).card ≤ 3 * (cubicUnitClasses 7 r).card := by
  decide

private theorem density_thirteen : ∀ r : ZMod 13,
    2 ≤ (cubicUnitClasses 13 r).card ∧
    2 * (unitClasses 13 r).card ≤ 9 * (cubicUnitClasses 13 r).card := by
  decide

theorem local_density (n : ℕ) (h6 : Nat.mod n 6 = 4) (hc : Compatible n) :
    2 ≤ (cubicResidues n).card ∧ 2 * (unitResidues n).card ≤ 27 * (cubicResidues n).card := by
  have hclass := (Conjectures.Cuts.Task200cb2ac309d434301f1b1c2 n).mp ⟨h6, hc⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hclass
  have h7 : (n : ZMod 7) ≠ 6 := by
    intro he
    have := (ZMod.natCast_eq_natCast_iff' n 6 7).mp he
    omega
  obtain ⟨h7pos, h7ratio⟩ := density_seven n h7
  obtain ⟨h13pos, h13ratio⟩ := density_thirteen n
  simp only [cubicResidues, unitResidues, pairedResidues, Finset.card_map, Finset.card_product]
  refine ⟨Nat.mul_le_mul h7pos h13pos, ?_⟩
  calc
    _ = (unitClasses 7 n).card * (2 * (unitClasses 13 n).card) := by ring
    _ ≤ (3 * (cubicUnitClasses 7 n).card) * (9 * (cubicUnitClasses 13 n).card) :=
      Nat.mul_le_mul h7ratio h13ratio
    _ = _ := by ring

theorem local_density_sharp {n : ℕ} (hn : Nat.mod n 91 = 64) :
    (cubicResidues n).card = 2 ∧ (unitResidues n).card = 27 := by
  have h91 : Nat.ModEq 91 n 64 := hn
  have h7 : (n : ZMod 7) = 1 :=
    ((ZMod.natCast_eq_natCast_iff n 64 7).mpr (h91.of_dvd (by decide))).trans (by decide)
  have h13 : (n : ZMod 13) = 12 :=
    ((ZMod.natCast_eq_natCast_iff n 64 13).mpr (h91.of_dvd (by decide))).trans (by decide)
  simp only [cubicResidues, unitResidues, pairedResidues, Finset.card_map, Finset.card_product, h7, h13]
  decide

/-- One complete period after imposing any further conditions of period coprime to 91. -/
def sieveResidues {d : ℕ} (hd : Nat.Coprime 91 d) (A : Finset (ZMod 91))
    (S : Finset (ZMod d)) : Finset (ZMod (91 * d)) :=
  (A ×ˢ S).map (ZMod.chineseRemainder hd).symm.toEquiv.toEmbedding

theorem local_density_after_sieving {n d : ℕ} (hd : Nat.Coprime 91 d)
    (h6 : Nat.mod n 6 = 4) (hc : Compatible n) (S : Finset (ZMod d)) :
    2 * S.card ≤ (sieveResidues hd (cubicResidues n) S).card ∧
    2 * (sieveResidues hd (unitResidues n) S).card ≤
      27 * (sieveResidues hd (cubicResidues n) S).card := by
  obtain ⟨hpos, hratio⟩ := local_density n h6 hc
  simp only [sieveResidues, Finset.card_map, Finset.card_product, ← Nat.mul_assoc]
  exact ⟨Nat.mul_le_mul_right _ hpos, Nat.mul_le_mul_right _ hratio⟩


private theorem cube_iff (d n : ℕ) :
    Cube d n ↔ ∃ u : ℕ, Nat.mod (u ^ 3) d = Nat.mod n d :=
  exists_congr fun u => ZMod.natCast_eq_natCast_iff' (u ^ 3) n d

def restrictCubes (d : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  if Cube d k then f k else 0

private def reflected (d : ℕ) (r : ZMod d) (h : ℕ → ℝ) (k : ℕ) : ℝ :=
  if Cube d (r - k) then h k else 0

private theorem convolution_reflect (d n : ℕ) (f h : ℕ → ℝ) :
    convolution (restrictCubes d f) h n = convolution f (reflected d n h) n := by
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ hpq
  have hadd : (p : ZMod d) + q = n := by
    simpa only [Nat.cast_add] using congrArg (fun x : ℕ => (x : ZMod d))
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hpq : p + q = n)
  have heq : (n : ZMod d) - q = p := sub_eq_iff_eq_add.mpr hadd.symm
  by_cases hc : Cube d p <;> simp [restrictCubes, reflected, heq, hc]

def Majorized (h G : ℕ → ℝ) : Prop := ∀ k, 0 ≤ h k ∧ h k ≤ G k

private theorem restrict_majorized {h G : ℕ → ℝ} (hh : Majorized h G) (d : ℕ) :
    Majorized (restrictCubes d h) G := by
  intro k
  by_cases hc : Cube d k
  · simpa [restrictCubes, hc] using hh k
  · simpa [restrictCubes, hc] using (hh k).1.trans (hh k).2

/-- One-sided convolution comparison against all functions bounded by the sieve majorant. -/
def SieveComparison (D : Finset ℕ) (B : ℕ) (w m G err : ℕ → ℝ) : Prop :=
  ∀ h : ℕ → ℝ, Majorized h G → ∃ E : Finset ℕ, E.card ≤ B ∧
    ∀ n ∈ D, n ∉ E → convolution m h n ≤ convolution w h n + err n

/-- On each target residue class the restriction on the first summand is a fixed test
on the second. Taking the union of the exceptional sets costs one factor of the modulus. -/
theorem restrict_comparison {D : Finset ℕ} {B : ℕ} {w m G err : ℕ → ℝ}
    (hc : SieveComparison D B w m G err) (d : ℕ) [NeZero d] :
    SieveComparison D (d * B) (restrictCubes d w) (restrictCubes d m) G err := by
  intro h hh
  have htest (r : ZMod d) : Majorized (reflected d r h) G := by
    intro k
    by_cases hcube : Cube d (r - k)
    · simpa [reflected, hcube] using hh k
    · simpa [reflected, hcube] using (hh k).1.trans (hh k).2
  choose E hsize hbound using fun r : ZMod d => hc (reflected d r h) (htest r)
  refine ⟨Finset.univ.biUnion E, ?_, ?_⟩
  · simpa only [Finset.card_univ, ZMod.card] using
      Finset.card_biUnion_le_card_mul Finset.univ E B (fun r _ => hsize r)
  · intro n hn hout
    have he : n ∉ E (n : ZMod d) := fun hmem =>
      hout (Finset.mem_biUnion.mpr ⟨(n : ZMod d), Finset.mem_univ _, hmem⟩)
    simpa only [convolution_reflect] using hbound (n : ZMod d) n hn he

private theorem represented_of_positive {w : ℕ → ℝ} {n : ℕ}
    (hs : ∀ p, w p ≠ 0 → Chen p)
    (hp : 0 < convolution (restrictCubes 7 w) (restrictCubes 13 w) n) : Represented n := by
  by_contra hn
  have hz : convolution (restrictCubes 7 w) (restrictCubes 13 w) n = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨p, q⟩ hpq
    by_cases hl : Cube 7 p
    · by_cases hr : Cube 13 q
      · by_cases hwp : w p = 0
        · simp [restrictCubes, hwp]
        by_cases hwq : w q = 0
        · simp [restrictCubes, hwq]
        exact (hn ⟨p, q, hs p hwp, hs q hwq, Finset.HasAntidiagonal.mem_antidiagonal.mp hpq,
          (cube_iff 7 p).mp hl, (cube_iff 13 q).mp hr⟩).elim
      · simp [restrictCubes, hr]
    · simp [restrictCubes, hl]
  exact (ne_of_gt hp) hz

/-- Analytic inputs on one block. The model may itself fail on an exceptional set. -/
def BlockEstimate (D : Finset ℕ) (B : ℕ) : Prop :=
  ∃ (w m G err : ℕ → ℝ) (E : Finset ℕ),
    (∀ p, w p ≠ 0 → Chen p) ∧ Majorized w G ∧ Majorized m G ∧
    SieveComparison (D.filter (fun n => Nat.mod n 6 = 4 ∧ Compatible n)) B w m G err ∧ E.card ≤ B ∧
    ∀ n ∈ D, Nat.mod n 6 = 4 → Compatible n → n ∉ E →
      2 * err n < convolution (restrictCubes 7 m) (restrictCubes 13 m) n

theorem exception_card_le {D : Finset ℕ} {B : ℕ} (hb : BlockEstimate D B) :
    (D.filter (fun n => Nat.mod n 6 = 4 ∧ Compatible n ∧ ¬ Represented n)).card ≤ 21 * B := by
  obtain ⟨w, m, G, err, E, hs, hw, hm, hc, hE, hlower⟩ := hb
  obtain ⟨L, hL, hleft⟩ := restrict_comparison hc 7 (restrictCubes 13 w) (restrict_majorized hw 13)
  obtain ⟨R, hR, hright⟩ := restrict_comparison hc 13 (restrictCubes 7 m) (restrict_majorized hm 7)
  have cover : D.filter (fun n => Nat.mod n 6 = 4 ∧ Compatible n ∧ ¬ Represented n) ⊆ L ∪ R ∪ E := by
    intro n hn
    obtain ⟨hnD, h6, hloc, hbad⟩ := Finset.mem_filter.mp hn
    by_contra hout
    simp only [Finset.mem_union, not_or] at hout
    have hadm : n ∈ D.filter (fun k => Nat.mod k 6 = 4 ∧ Compatible k) :=
      Finset.mem_filter.mpr ⟨hnD, h6, hloc⟩
    have h₁ := hleft n hadm hout.1.1
    have h₂ := hright n hadm hout.1.2
    rw [convolution_comm (restrictCubes 13 m), convolution_comm (restrictCubes 13 w)] at h₂
    exact hbad (represented_of_positive hs (by linarith [hlower n hnD h6 hloc hout.2]))
  calc
    _ ≤ (L ∪ R ∪ E).card := Finset.card_le_card cover
    _ ≤ (L ∪ R).card + E.card := Finset.card_union_le _ _
    _ ≤ L.card + R.card + E.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 21 * B := by omega


/-- A power saving for the sieve comparison and the model gives the same exponent for the
frozen statement. Both analytic estimates are explicit inputs to this reduction. -/
theorem of_block_estimates {δ C : ℝ} {T : ℕ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hC : 0 < C)
    (h : ∀ X : ℕ, T ≤ X → ∃ B : ℕ,
      (B : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) ∧ BlockEstimate (Finset.Icc X (2 * X)) B) :
    (by
  classical
  exact let ch := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length≤2; ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc X (2*X)).filter (fun n : ℕ => Nat.mod n 6=4 ∧ (∃ a b : ℕ, a<91 ∧ b<91 ∧ (a*(a+2)*b*(b+2)).Coprime 91 ∧ Nat.mod (a+b) 91=Nat.mod n 91 ∧ (∃ u : ℕ, Nat.mod (u^3) 7=Nat.mod a 7) ∧ (∃ v : ℕ, Nat.mod (v^3) 13=Nat.mod b 13)) ∧ ¬ (∃ p q : ℕ, ch p ∧ ch q ∧ p+q=n ∧ (∃ u : ℕ, Nat.mod (u^3) 7=Nat.mod p 7) ∧ (∃ v : ℕ, Nat.mod (v^3) 13=Nat.mod q 13)))).card:ℝ)≤C*(X:ℝ)^(1-δ)) := by
  refine ⟨δ, 21 * C, hδ, hδ₁, by positivity, T, ?_⟩
  intro X hX
  obtain ⟨B, hB, hb⟩ := h X hX
  have hcard : (((Finset.Icc X (2 * X)).filter
      (fun n => Nat.mod n 6 = 4 ∧ Compatible n ∧ ¬ Represented n)).card : ℝ) ≤ 21 * (B : ℝ) := by
    exact_mod_cast exception_card_le hb
  exact hcard.trans (by linarith only [hB] : 21 * (B : ℝ) ≤ (21 * C) * (X : ℝ) ^ (1 - δ))

namespace RoughModel

open Finset
open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley

private def fourRoots (n d : ℕ) : Finset (ZMod d) := {0, -2, (n : ZMod d), (n : ZMod d) + 2}

/-- Bad left-summand residues for the four linear forms, including both cube restrictions. -/
def bad (n d : ℕ) : Finset (ZMod d) :=
  if h : d = 7 then h.symm ▸ (cubicUnitClasses 7 n)ᶜ
  else if h : d = 13 then h.symm ▸ ((cubicUnitClasses 13 n).map
    (Equiv.subLeft (n : ZMod 13)).toEmbedding)ᶜ
  else fourRoots n d

def density (n p : ℕ) : ℝ := ((bad n p).card : ℝ) / p

private theorem fourRoots_card (n d : ℕ) : (fourRoots n d).card ≤ 4 := by
  unfold fourRoots
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_le_two 1)) 1)

private theorem weight_bounds {n p : ℕ} (hp : p.Prime) (h6 : Nat.mod n 6 = 4)
    (hc : Compatible n) :
    0 ≤ density n p ∧ density n p ≤ 12 / 13 ∧ density n p ≤ 13 / (p : ℝ) := by
  have hn7 : (n : ZMod 7) ≠ 6 := by
    have h := (Conjectures.Cuts.Task200cb2ac309d434301f1b1c2 n).mp ⟨h6, hc⟩
    simp only [mem_insert, mem_singleton] at h
    intro he
    have := (ZMod.natCast_eq_natCast_iff' n 6 7).mp he
    omega
  have hmod6 : Nat.ModEq 6 n 4 := h6
  have hcard : (bad n p).card < p ∧ (bad n p).card ≤ 13 := by
    by_cases h7 : p = 7
    · subst p
      have hs := (density_seven n hn7).1
      simp only [bad, dite_eq_left, card_compl, ZMod.card]
      omega
    by_cases h13 : p = 13
    · subst p
      have hs := (density_thirteen n).1
      simp only [bad, dite_eq_right (by decide : (13:ℕ) ≠ 7), dite_eq_left, card_compl, card_map, ZMod.card]
      omega
    rw [bad, dite_eq_right h7, dite_eq_right h13]
    have h4 := fourRoots_card n p
    refine ⟨?_, by omega⟩
    by_cases hp4 : 4 < p
    · omega
    have hor : p = 2 ∨ p = 3 := by
      have := hp.two_le
      interval_cases p <;> norm_num at *
    rcases hor with rfl | rfl
    · have he : (n : ZMod 2) = 0 := ((ZMod.natCast_eq_natCast_iff n 4 2).mpr (hmod6.of_dvd (by decide))).trans (by decide)
      unfold fourRoots
      rw [he]
      decide
    · have he : (n : ZMod 3) = 1 := ((ZMod.natCast_eq_natCast_iff n 4 3).mpr (hmod6.of_dvd (by decide))).trans (by decide)
      unfold fourRoots
      rw [he]
      decide
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold density
  refine ⟨by positivity, ?_, div_le_div_of_nonneg_right (by exact_mod_cast hcard.2) hpos.le⟩
  rw [div_le_div_iff₀ hpos (by norm_num)]
  have hk : (bad n p).card + 1 ≤ p := hcard.1
  by_cases hp13 : p ≤ 13
  · exact_mod_cast (by omega : (bad n p).card * 13 ≤ 12 * p)
  · by_cases h : p = 7 ∨ p = 13
    · omega
    have h4 : (bad n p).card ≤ 4 := by
      simpa only [bad, dite_eq_right (not_or.mp h).1, dite_eq_right (not_or.mp h).2] using fourRoots_card n p
    exact_mod_cast (by omega : (bad n p).card * 13 ≤ 12 * p)

private theorem simultaneous_classes (A : (p : ℕ) → Finset (ZMod p)) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    ∃ R : Finset (ZMod (∏ p ∈ s, p)),
      R.card = ∏ p ∈ s, (A p).card ∧
      ∀ k : ℕ, (k : ZMod (∏ p ∈ s, p)) ∈ R ↔ ∀ p ∈ s, (k : ZMod p) ∈ A p := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, notMem_empty, false_implies, forall_const, iff_true]
    exact ⟨univ, by simp, fun _ => mem_univ _⟩
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self _ _)
    obtain ⟨R, hR, hmem⟩ := ih (fun q hq => hs q (mem_insert_of_mem hq))
    let d := ∏ q ∈ s, q
    have cop : p.Coprime d := Nat.coprime_prod_right_iff.mpr
      (fun q hq => (Nat.coprime_primes hp (hs q (mem_insert_of_mem hq))).mpr
        (fun he => hps (he ▸ hq)))
    rw [prod_insert (f := fun q : ℕ => q) hps, prod_insert (f := fun q => (A q).card) hps]
    let e := ZMod.chineseRemainder cop
    refine ⟨((A p ×ˢ R).map e.symm.toEquiv.toEmbedding), by simp [hR], ?_⟩
    intro k
    rw [mem_map_equiv]
    change e (k : ZMod (p*d)) ∈ A p ×ˢ R ↔ _
    rw [map_natCast, mem_product, forall_mem_insert]
    exact and_congr_right (fun _ => hmem k)

private theorem interval_discrepancy (a b d : ℕ) (hab : a ≤ b) (hd : 0 < d) (R : Finset (ZMod d)) :
    |(((Icc a b).filter (fun x : ℕ => (x : ZMod d) ∈ R)).card : ℝ) -
      ((b-a+1 : ℕ) : ℝ) * R.card / d| ≤ R.card := by
  let : NeZero d := ⟨hd.ne'⟩
  let C := fun r : ZMod d => (((Icc a b).filter (fun x : ℕ => (x : ZMod d) = r)).card : ℝ)
  let L : ℝ := (b-a+1 : ℕ)
  have h (r : ZMod d) : |C r - L / d| ≤ 1 := by
    have he (x : ℕ) : (x : ZMod d) = r ↔ Nat.ModEq d x r.val := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    simpa only [C, L, he] using
      Conjectures.Goldbach.FareyFullSieveRemainder_aux.card_modEq_Icc d r.val a b hd hab
  have hsum := sum_card_fiberwise_eq_card_filter (Icc a b) R (fun x : ℕ => (x : ZMod d))
  rw [← hsum, Nat.cast_sum]
  change |(∑ r ∈ R, C r) - L * R.card / d| ≤ R.card
  rw [show L * R.card / d = ∑ _r ∈ R, L / d by simp; ring, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun r _ => h r)).trans_eq (by simp))

private theorem intersection_discrepancy (a b n : ℕ) (hab : a ≤ b) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    |intersectionCount (Icc a b) (fun p x : ℕ => (x : ZMod p) ∈ bad n p) s -
      ((b-a+1 : ℕ) : ℝ) * ∏ p ∈ s, density n p| ≤ ((∏ p ∈ s, p : ℕ) : ℝ) := by
  let d := ∏ p ∈ s, p
  have hd : 0 < d := prod_pos fun p h => (hs p h).pos
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨R, hR, hm⟩ := simultaneous_classes (bad n) s hs
  have bound := interval_discrepancy a b d hab hd R
  have hcap : R.card ≤ d := (card_le_univ R).trans_eq (ZMod.card d)
  have hw : (∏ p ∈ s, density n p) = (R.card : ℝ) / d := by
    simp only [density, prod_div_distrib, hR, d, Nat.cast_prod]
  rw [hw, ← mul_div_assoc]
  simpa only [intersectionCount, hm, d] using bound.trans (by exact_mod_cast hcap : (R.card : ℝ) ≤ d)

private theorem gap_exp {x : ℝ} (_hx : 0 ≤ x) (hx' : x ≤ 12 / 13) :
    -x - 13 * x ^ 2 ≤ Real.log (1-x) := by
  have ht : 0 < 1-x := by linarith
  have hle : (1-x)⁻¹ ≤ 13 := (inv_le_comm₀ ht (by norm_num : (0:ℝ) < 13)).mpr (by linarith)
  have he := inv_mul_cancel₀ ht.ne'
  have hsq := mul_le_mul_of_nonneg_right hle (sq_nonneg x)
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos ht)
  nlinarith [congrArg (fun t : ℝ => t * x) he]

private theorem block_controls (n z : ℕ) (h6 : Nat.mod n 6 = 4) (hc : Compatible n)
    (hz : 2 ≤ z) (j : ℕ) :
    (∑ p ∈ FareyBrun.blocks 1 z j, density n p) ≤ 52 ∧
    Real.exp (-676) ≤ ∏ p ∈ FareyBrun.blocks 1 z j, (1-density n p) := by
  let P := FareyBrun.blocks 1 z j
  have hw (p : ℕ) (hp : p ∈ P) := weight_bounds (FareyBrun.blocks_prime 1 z j p hp) h6 hc
  have hsum : (∑ p ∈ P, density n p) ≤ 52 := calc
    _ ≤ ∑ p ∈ P, (13/2 : ℝ) * (2/(p:ℝ)) := sum_le_sum (fun p hp =>
      (hw p hp).2.2.trans_eq (by ring))
    _ = (13/2 : ℝ) * ∑ p ∈ P, 2/(p:ℝ) := (mul_sum ..).symm
    _ ≤ 52 := by linarith [FareyBrun.block_mass 1 z j hz]
  refine ⟨hsum, ?_⟩
  have hlog (p : ℕ) (hp : p ∈ P) : -13*density n p ≤ Real.log (1-density n p) := by
    have t := hw p hp
    have h := gap_exp t.1 t.2.1
    nlinarith [mul_nonneg t.1 (sub_nonneg.mpr t.2.1)]
  calc
    Real.exp (-676) ≤ Real.exp (∑ p ∈ P, -13*density n p) := by
      rw [← mul_sum]
      apply Real.exp_le_exp.mpr
      linarith
    _ ≤ Real.exp (∑ p ∈ P, Real.log (1-density n p)) :=
      Real.exp_le_exp.mpr (sum_le_sum hlog)
    _ = _ := by rw [Real.exp_sum]; exact prod_congr rfl (fun p hp => Real.exp_log (by linarith [(hw p hp).2.1]))

private theorem exists_rank : ∃ K : ℕ, ∀ {m : ℕ} (S V : Fin m → ℝ),
    (∀ j, 0 ≤ S j ∧ S j ≤ 52) → (∀ j, Real.exp (-676) ≤ V j) →
    (∑ j, (S j ^ (2 * FareyBrun.rank K j.val + 1) /
      ((2 * FareyBrun.rank K j.val + 1).factorial : ℝ)) / V j) ≤ 1/8 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (8 * Real.exp 104 / Real.exp (-676))
  have htwo : (8 * Real.exp 104 / Real.exp (-676)) ≤ (2:ℝ)^K :=
    hK.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=K)).le)
  refine ⟨K, ?_⟩
  intro m S V hS hV
  let k := fun j : Fin m => 2 * FareyBrun.rank K j.val + 1
  let t := fun i : ℕ => (104:ℝ)^i / (i.factorial : ℝ)
  have hdiv (j : Fin m) : 8 * Real.exp 104 ≤ 2^(k j) * V j := by
    have hidx : K ≤ k j := by dsimp [k, FareyBrun.rank]; omega
    have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hidx
    exact ((div_le_iff₀ (Real.exp_pos _)).mp htwo).trans
      (mul_le_mul hpow (hV j) (Real.exp_pos _).le (by positivity))
  have hterm (j : Fin m) : (S j ^ k j / ((k j).factorial : ℝ)) / V j ≤ t (k j) / (8 * Real.exp 104) := by
    have hv := (Real.exp_pos _).trans_le (hV j)
    have hfac : (0:ℝ) < (k j).factorial := by positivity
    dsimp [t]
    rw [div_div, div_div, div_le_div_iff₀ (mul_pos hfac hv) (by positivity)]
    have hh := mul_le_mul (pow_le_pow_left₀ (hS j).1 (hS j).2 (k j)) (hdiv j)
      (by positivity : 0 ≤ 8 * Real.exp 104) (by positivity)
    calc
      _ = (S j ^ k j * (8 * Real.exp 104)) * ((k j).factorial : ℝ) := by ring
      _ ≤ (52 ^ k j * (2 ^ k j * V j)) * ((k j).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hh hfac.le
      _ = _ := by rw [show (104:ℝ) = 52*2 by norm_num, mul_pow]; ring
  have hinj : Function.Injective k := by
    intro i j hh
    apply Fin.ext
    dsimp [k, FareyBrun.rank] at hh
    omega
  have hsum : ∑ j : Fin m, t (k j) ≤ Real.exp 104 := by
    rw [← sum_image (f := t) (g := k) (hinj.injOn)]
    have hsub : univ.image k ⊆ range (2*(K+m+2)+1) := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := mem_image.mp ha
      apply mem_range.mpr
      dsimp [k, FareyBrun.rank]
      omega
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by dsimp [t]; positivity)).trans
      (Real.sum_le_exp_of_nonneg (by norm_num) _)
  apply (sum_le_sum (fun j _ => hterm j)).trans
  rw [← sum_div]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

def localProduct (n z : ℕ) : ℝ := ∏ p ∈ FareyBrun.primes z, (1 - density n p)

def roughCount (a b n z : ℕ) : ℕ :=
  ((Icc a b).filter fun x : ℕ => ∀ p ∈ FareyBrun.primes z, (x : ZMod p) ∉ bad n p).card

private theorem window_lower : ∃ K : ℕ, ∀ n z a b : ℕ, Nat.mod n 6 = 4 → Compatible n →
    2 ≤ z → a ≤ b →
    ((b-a+1 : ℕ):ℝ) * localProduct n z / 2 -
      (1+2*(FareyBrun.blockCount z:ℝ)) * ((z^(8*(K+2)) : ℕ):ℝ)^2 ≤ roughCount a b n z := by
  obtain ⟨K, hK⟩ := exists_rank
  refine ⟨K, ?_⟩
  intro n z a b h6 hc hz hab
  let m := FareyBrun.blockCount z
  let P := fun j : Fin m => FareyBrun.blocks 1 z j.val
  let r := fun j : Fin m => FareyBrun.rank K j.val
  let W := z ^ (8*(K+2))
  have hp (j : Fin m) (p : ℕ) (h : p ∈ P j) := FareyBrun.blocks_prime 1 z j.val p h
  have hd : Pairwise (fun i j => Disjoint (P i) (P j)) := FareyBrun.block_disjoint 1 z hz
  have hgood : FareyBrun.good 1 z = FareyBrun.primes z := by
    apply filter_true_of_mem
    intro p hp
    exact fun h => (mem_filter.mp hp).2.ne_one (Nat.dvd_one.mp h)
  have hcov : univ.biUnion P = FareyBrun.primes z := (FareyBrun.block_cover 1 z hz).trans hgood
  have htail := hK (fun j : Fin m => ∑ p ∈ P j, density n p)
    (fun j => ∏ p ∈ P j, (1 - density n p))
    (fun j => ⟨sum_nonneg (fun p h => (weight_bounds (hp j p h) h6 hc).1),
      (block_controls n z h6 hc hz j.val).1⟩) (fun j => (block_controls n z h6 hc hz j.val).2)
  have hweight (j : Fin m) (p : ℕ) (h : p ∈ P j) :
      0 ≤ density n p ∧ density n p < 1 :=
    ⟨(weight_bounds (hp j p h) h6 hc).1, lt_of_le_of_lt (weight_bounds (hp j p h) h6 hc).2.1 (by norm_num)⟩
  have hround (k : Fin m → ℕ) (hk : ∀ j, k j ≤ 2*r j+1) :
      ∃ E : ℝ, (choices P k).card * E ≤ (W:ℝ)^2 ∧ ∀ f ∈ choices P k,
      |intersectionCount (Icc a b) (fun p x : ℕ => (x : ZMod p) ∈ bad n p) (selected f) -
       ((b-a+1 : ℕ):ℝ) * ∏ j, ∏ p ∈ f j, density n p| ≤ E := by
    have hs (f : Fin m → Finset ℕ) (hf : f ∈ choices P k) : selectedProduct f ≤ W := by
      have hr := FareyBrun.rank_support K P hd (show (1:ℝ) ≤ z by exact_mod_cast (by omega : 1 ≤ z))
        (fun j p h => (mem_filter.mp h).2.2) k hk hf
      exact_mod_cast hr
    refine ⟨W, ?_, ?_⟩
    · have hcard : ((choices P k).card : ℝ) ≤ W := by exact_mod_cast choices_card_le_of_product_le P hp hd k W hs
      simpa [sq] using mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg (α:=ℝ) W)
    · intro f hf
      have hw : (∏ p ∈ selected f, density n p) = ∏ j, ∏ p ∈ f j, density n p := by
        apply prod_biUnion
        intro j _ i _ hji
        exact (hd hji).mono (mem_choices.mp hf j).1 (mem_choices.mp hf i).1
      rw [← hw]
      exact (intersection_discrepancy a b n hab (selected f) (selected_primes hp hf)).trans (by exact_mod_cast hs f hf)
  have h := FareyBrun.finite_block_lower (Icc a b) P (fun p x : ℕ => (x:ZMod p) ∈ bad n p)
    r (density n) ((b-a+1 : ℕ):ℝ) ((W:ℝ)^2) (1/8) (by positivity) hweight htail hround
  have hprod : (∏ j, ∏ p ∈ P j, (1-density n p)) = localProduct n z := by
    unfold localProduct
    rw [← hcov, prod_biUnion (hd.set_pairwise _)]
  have hset (x : ℕ) : (∀ j p, p ∈ P j → (x:ZMod p) ∉ bad n p) ↔ ∀ p ∈ FareyBrun.primes z, (x:ZMod p) ∉ bad n p := by
    rw [←hcov]
    simp only [mem_biUnion, mem_univ, true_and]
    aesop
  simp only [hprod, hset, Fintype.card_fin] at h
  have hV : 0 ≤ localProduct n z := prod_nonneg (fun p h => by
    have ht := (weight_bounds (mem_filter.mp h).2 h6 hc).2.1
    linarith)
  have hExp : Real.exp (1/8) ≤ 3 := (Real.exp_le_exp.mpr (by norm_num : (1/8:ℝ) ≤ 1)).trans
    (le_of_lt (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3))
  apply le_trans _ h
  dsimp only [m,W]
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (b-a+1)) hV) (sub_nonneg.mpr hExp)]

def primeSurvival (z : ℕ) : ℝ := ∏ p ∈ FareyBrun.primes z, (1 - (p:ℝ)⁻¹)

private theorem survival_pos (z : ℕ) : 0 < primeSurvival z := by
  apply prod_pos
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)

private def eulerConstant : ℝ := Real.exp (-2400 * ∑' k : ℕ, ((k:ℝ)^2)⁻¹)

private theorem prime_factor_lower {n p : ℕ} (hp : p.Prime) (h6 : Nat.mod n 6 = 4)
    (hc : Compatible n) :
    Real.exp (-2400 * ((p:ℝ)^2)⁻¹) * (1-(p:ℝ)⁻¹)^4 ≤ 1 - density n p := by
  let x := (p:ℝ)⁻¹
  let w := density n p
  have hpos : 0 < x := inv_pos.mpr (by exact_mod_cast hp.pos)
  have hx1 : 0 < 1-x := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  obtain ⟨hw0, hw1, hw13⟩ := weight_bounds hp h6 hc
  have hwp : w ≤ 13*x := by simpa [w,x,div_eq_mul_inv] using hw13
  have hw : w ≤ 4*x+169*x^2 := by
    by_cases h : p = 7 ∨ p = 13
    · rcases h with rfl|rfl <;> dsimp [x,w] <;> norm_num at * <;> linarith
    · have h4 : (bad n p).card ≤ 4 := by
        simpa only [bad, dite_eq_right (not_or.mp h).1, dite_eq_right (not_or.mp h).2] using fourRoots_card n p
      have hh : w ≤ 4*x := by
        dsimp [w,x,density]
        rw [div_eq_mul_inv]
        gcongr
        exact_mod_cast h4
      linarith [sq_nonneg x]
  have hsq : w^2 ≤ (13*x)^2 := pow_le_pow_left₀ hw0 hwp 2
  have hlog : -2400*x^2 + 4*Real.log (1-x) ≤ Real.log (1-w) := by
    have h1 := gap_exp hw0 hw1
    change -w - 13*w^2 ≤ _ at h1
    nlinarith [Real.log_le_sub_one_of_pos hx1, sq_nonneg x]
  have hE := Real.exp_le_exp.mpr hlog
  rw [Real.exp_add, Real.exp_log (by linarith : 0 < 1-w)] at hE
  have h4exp : Real.exp (4*Real.log (1-x)) = (1-x)^4 := by
    rw [show (4:ℝ) = (4:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hx1]
  rw [h4exp] at hE
  simpa only [x,w,inv_pow] using hE

private theorem euler_lower {n : ℕ} (h6 : Nat.mod n 6 = 4) (hc : Compatible n) (z : ℕ) :
    eulerConstant * (primeSurvival z)^4 ≤ localProduct n z := by
  let P := FareyBrun.primes z
  have hs := (Real.summable_nat_pow_inv.mpr (by decide : 1<2)).sum_le_tsum P (fun _ _ => by positivity)
  have he : eulerConstant ≤ ∏ p ∈ P, Real.exp (-2400 * ((p:ℝ)^2)⁻¹) := by
    rw [← Real.exp_sum, ← mul_sum]
    apply Real.exp_le_exp.mpr
    linarith
  apply le_trans (mul_le_mul_of_nonneg_right he (by positivity))
  unfold primeSurvival localProduct
  rw [← prod_pow, ← prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp =>
    prime_factor_lower (mem_filter.mp hp).2 h6 hc

/-- The four-form sieve has the predicted lower order in every sufficiently long interval
at any sufficiently small fixed power cutoff. The lower constant is uniform in the power. -/
theorem power_cutoff_count :
    ∃ U₀ : ℕ, 0 < U₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ U : ℕ, U₀ ≤ U → ∀ᶠ X : ℕ in Filter.atTop,
      13 ≤ FareyBrun.cut X U ∧ ∀ n a b : ℕ, Nat.mod n 6 = 4 → Compatible n →
      a ≤ b → X ≤ 8*(b-a+1) →
      c * ((b-a+1 : ℕ):ℝ) * primeSurvival (FareyBrun.cut X U)^4 ≤
        roughCount a b n (FareyBrun.cut X U) ∧
      ((b-a+1 : ℕ):ℝ) * localProduct n (FareyBrun.cut X U) / 4 ≤
        roughCount a b n (FareyBrun.cut X U) := by
  obtain ⟨K,hK⟩ := window_lower
  obtain ⟨c,hcpos,hc⟩ := FareyBrun.mertens_weak_floor
  let U₀ := 4096 + 1024*K
  have hU₀ : 0 < U₀ := by dsimp [U₀]; omega
  have he : 0 < eulerConstant := Real.exp_pos _
  refine ⟨U₀,hU₀,eulerConstant/4,by positivity,?_⟩
  intro U hUmin
  have hU : 4096 ≤ U := by dsimp only [U₀] at hUmin; omega
  have hU0 : 0 < U := by omega
  have hcut := ((tendsto_rpow_atTop (by positivity : (0:ℝ)<1/(U:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 13
  have hlarge := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (32 / (eulerConstant*c^4))
  filter_upwards [hcut, hlarge, FareyBrun.count_eventually, Filter.eventually_ge_atTop (2:ℕ)]
    with X hz0 hlarge hblock hX
  let z := FareyBrun.cut X U
  have hz : 13 ≤ z := Nat.le_floor hz0
  refine ⟨hz, ?_⟩
  intro n a b h6 hloc hab hlength
  have hzX : z ≤ X := (FareyBrun.cut_le_sqrt X U (by omega) (by omega)).trans (Nat.sqrt_le_self _)
  have hXpos : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hW : ((z^(8*(K+2)):ℕ):ℝ) ≤ (X:ℝ)^(1/16:ℝ) := by
    apply le_trans _ (FareyBrun.support_cut (by omega : 1≤X) hU)
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0<z)
      (by dsimp only [U₀] at hUmin; omega : 8*(K+2) ≤ 8*(U/1024+2))
  have hrem : (1+2*(FareyBrun.blockCount z:ℝ)) * ((z^(8*(K+2)):ℕ):ℝ)^2 ≤ (X:ℝ)^(1/4:ℝ) := by
    apply (mul_le_mul (hblock z (by omega) hzX) (pow_le_pow_left₀ (by positivity) hW 2)
      (by positivity) (by positivity)).trans_eq
    rw [← Real.rpow_mul_natCast hXpos.le, ← Real.rpow_add hXpos]
    norm_num
  have hsurv := pow_le_pow_left₀ (by positivity) (hc X z hX hzX) 4
  change (c*(X:ℝ)^(-(1/16):ℝ))^4 ≤ primeSurvival z ^ 4 at hsurv
  rw [mul_pow, ← Real.rpow_mul_natCast hXpos.le] at hsurv
  norm_num at hsurv
  have hlen : (X:ℝ) ≤ 8*((b-a+1 : ℕ):ℝ) := by exact_mod_cast hlength
  have hratio : 32 * (X:ℝ)^(1/4:ℝ) ≤ (eulerConstant*c^4) * (X:ℝ)^(3/4:ℝ) := by
    change 32/(eulerConstant*c^4) ≤ (X:ℝ)^(1/2:ℝ) at hlarge
    have h := (div_le_iff₀ (by positivity : 0 < eulerConstant*c^4)).mp hlarge
    have hm := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (X:ℝ)^(1/4:ℝ))
    rwa [mul_right_comm, ← Real.rpow_add hXpos, show (1/2:ℝ)+1/4=3/4 by norm_num,
      mul_comm _ (eulerConstant*c^4)] at hm
  have hmain : (X:ℝ)^(1/4:ℝ) ≤ eulerConstant/4 * ((b-a+1 : ℕ):ℝ) * primeSurvival z^4 := by
    have hxp : (X:ℝ)^(3/4:ℝ) = X * (X:ℝ)^(-(1/4):ℝ) := by
      rw [mul_comm, ← Real.rpow_add_one hXpos.ne']
      norm_num
    rw [hxp] at hratio
    have hm := mul_le_mul hlen hsurv (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hm he.le]
  have hd := euler_lower h6 hloc z
  have hs := hK n z a b h6 hloc (by omega) hab
  have hV := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) (b-a+1))
  constructor <;> nlinarith only [hmain, hV, hs, hrem]


/-- The same small primes are removed from each of the two forms in one summand. -/
def Sifted (z k : ℕ) : Prop :=
  ∀ d ∈ FareyBrun.primes z, (k : ZMod d) ≠ 0 ∧ (k : ZMod d) + 2 ≠ 0

def modelWeight (N z k : ℕ) : ℝ :=
  if N/2 < k ∧ k ≤ N ∧ Sifted z k then (primeSurvival z)⁻¹^2 else 0

private theorem sifted_pair {p q z : ℕ} (hz : 13 ≤ z)
    (hh : ∀ d ∈ FareyBrun.primes z, (p : ZMod d) ∉ bad (p+q) d) :
    Sifted z p ∧ Sifted z q ∧ Cube 7 p ∧ Cube 13 q := by
  have hp7 : 7 ∈ FareyBrun.primes z := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
  have hp13 : 13 ∈ FareyBrun.primes z := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hz⟩,by decide⟩
  have hg7 : (p : ZMod 7) ∈ cubicUnitClasses 7 (p+q) := by
    simpa only [bad, dite_eq_left, notMem_compl, Nat.cast_add] using hh 7 hp7
  have hg13 : (q : ZMod 13) ∈ cubicUnitClasses 13 (p+q) := by
    have h := hh 13 hp13
    simp only [bad, dite_eq_right (by decide : (13:ℕ) ≠ 7), dite_eq_left, notMem_compl,
      mem_map_equiv, Nat.cast_add] at h
    have he : (Equiv.subLeft ((p:ZMod 13)+q)).symm p = q :=
      (Equiv.symm_apply_eq _).mpr (by simp [Equiv.subLeft_apply])
    simpa only [he] using h
  obtain ⟨hu7, hcube7⟩ := mem_cubicUnitClasses.mp hg7
  obtain ⟨hu13, hcube13⟩ := mem_cubicUnitClasses.mp hg13
  have hu (d : ℕ) (hd : d ∈ FareyBrun.primes z) :
      ((p : ZMod d) ≠ 0 ∧ (p : ZMod d)+2 ≠ 0) ∧
      ((q : ZMod d) ≠ 0 ∧ (q : ZMod d)+2 ≠ 0) := by
    by_cases h : d = 7
    · subst d
      simpa [unitClasses, and_assoc] using hu7
    by_cases h' : d = 13
    · subst d
      simpa [unitClasses, and_assoc, and_left_comm, and_comm] using hu13
    have hgood := hh d hd
    simp only [bad, dite_eq_right h, dite_eq_right h', fourRoots, mem_insert, mem_singleton,
      Nat.cast_add, not_or] at hgood
    refine ⟨⟨hgood.1, fun e => hgood.2.1 (eq_neg_iff_add_eq_zero.mpr e)⟩,
      ⟨fun e => hgood.2.2.1 (by rw [e,add_zero]),
       fun e => hgood.2.2.2 (by rw [add_assoc,e,add_zero])⟩⟩
  exact ⟨fun d hd => (hu d hd).1, fun d hd => (hu d hd).2, hcube7, hcube13⟩

private theorem count_le_conv {N n z a b : ℕ} (hz : 13 ≤ z)
    (hwindow : ∀ p ∈ Icc a b, p ≤ n ∧ N/2 < p ∧ p ≤ N ∧ N/2 < n-p ∧ n-p ≤ N) :
    (roughCount a b n z : ℝ) * (primeSurvival z)⁻¹^4 ≤
      convolution (restrictCubes 7 (modelWeight N z)) (restrictCubes 13 (modelWeight N z)) n := by
  let S := (Icc a b).filter fun p : ℕ => ∀ d ∈ FareyBrun.primes z, (p : ZMod d) ∉ bad n d
  let F := fun p q => restrictCubes 7 (modelWeight N z) p * restrictCubes 13 (modelWeight N z) q
  have hs : S ⊆ range n.succ := fun p hp => mem_range.mpr (Nat.lt_succ_of_le
    (hwindow p (mem_filter.mp hp).1).1)
  have term (p : ℕ) (hp : p ∈ S) : F p (n-p) = (primeSurvival z)⁻¹^4 := by
    obtain ⟨hmem, hgood⟩ := mem_filter.mp hp
    obtain ⟨hpn, hp1, hp2, hq1, hq2⟩ := hwindow p hmem
    have hn : p + (n-p) = n := by omega
    obtain ⟨hsp,hsq,hcp,hcq⟩ := sifted_pair (p:=p) (q:=n-p) hz (by simpa only [hn] using hgood)
    simp only [F,restrictCubes, ite_eq_left hcp, ite_eq_left hcq, modelWeight,
      ite_eq_left (And.intro hp1 (And.intro hp2 hsp)), ite_eq_left (And.intro hq1 (And.intro hq2 hsq))]
    ring
  have hnonneg (d k : ℕ) : 0 ≤ restrictCubes d (modelWeight N z) k := by
    unfold restrictCubes modelWeight
    split_ifs <;> positivity
  change (S.card:ℝ) * _ ≤ ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n, F t.1 t.2
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
  calc
    _ = ∑ _p ∈ S, (primeSurvival z)⁻¹^4 := by simp
    _ = ∑ p ∈ S, F p (n-p) := sum_congr rfl fun p hp => (term p hp).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun p _ _ => mul_nonneg (hnonneg 7 p) (hnonneg 13 (n-p))

/-- The normalized rough-pair model has a positive linear convolution on every
locally admissible target in the central window. The second bound keeps its local factors. -/
theorem model_convolution_lower :
    ∃ U₀ : ℕ, 0 < U₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ U : ℕ, U₀ ≤ U → ∀ᶠ N : ℕ in Filter.atTop,
      ∀ n : ℕ, 5*N ≤ 4*n → 4*n ≤ 7*N → Nat.mod n 6 = 4 → Compatible n →
      let z := FareyBrun.cut N U
      let conv := convolution (restrictCubes 7 (modelWeight N z)) (restrictCubes 13 (modelWeight N z)) n
      c * N ≤ conv ∧ (N:ℝ) * localProduct n z / (32 * primeSurvival z^4) ≤ conv := by
  obtain ⟨U₀,hU₀,c,hc,hs⟩ := power_cutoff_count
  refine ⟨U₀,hU₀,c/8,by positivity,?_⟩
  intro U hU
  filter_upwards [hs U hU, Filter.eventually_ge_atTop (96:ℕ)] with N hN h96
  intro n hn₁ hn₂ h6 hcompat
  let a := n/2-N/12
  let b := n/2+N/12
  let z := FareyBrun.cut N U
  have hab : a ≤ b := by dsimp [a,b]; omega
  have hlen : N ≤ 8*(b-a+1) := by dsimp [a,b]; omega
  have hwin (p : ℕ) (hp : p ∈ Icc a b) :
      p ≤ n ∧ N/2 < p ∧ p ≤ N ∧ N/2 < n-p ∧ n-p ≤ N := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hp
    dsimp only [a,b] at h₁ h₂
    omega
  have hp := count_le_conv hN.1 hwin
  obtain ⟨hcount,hfactor⟩ := hN.2 n a b h6 hcompat hab hlen
  have hl : (N:ℝ) ≤ 8*((b-a+1 : ℕ):ℝ) := by exact_mod_cast hlen
  have hV := survival_pos z
  have hloc := (mul_pos (Real.exp_pos _) (pow_pos hV 4)).le.trans (euler_lower h6 hcompat z)
  change _ ≤ _ ∧ _ ≤ _
  constructor
  · apply le_trans _ hp
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hV 4)]
    nlinarith only [hcount, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hc.le)
      (pow_pos hV 4).le]
  · apply le_trans _ hp
    rw [inv_pow, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (pow_pos hV 4)).mpr
    have hm : (N:ℝ) * localProduct n z ≤ roughCount a b n z * 32 := by
      nlinarith only [mul_le_mul_of_nonneg_right hl hloc, hfactor]
    nlinarith only [mul_le_mul_of_nonneg_right hm (pow_pos hV 4).le]

private def discriminantPart (n : ℕ) := n*(n+2)*(n+4)

def ordinaryFactor (n p : ℕ) : ℝ :=
  (1-((fourRoots n p).card:ℝ)/p) / (1-(p:ℝ)⁻¹)^4

def finiteSeries (n Y : ℕ) : ℝ := ∏ p ∈ FareyBrun.primes Y, ordinaryFactor n p

private theorem numerator_nonneg {p : ℕ} (hp : p.Prime) (n : ℕ) :
    0 ≤ 1-((fourRoots n p).card:ℝ)/p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have h : (fourRoots n p).card ≤ p := by simpa using (card_le_univ (fourRoots n p))
  rw [sub_nonneg, div_le_one (by exact_mod_cast hp.pos)]
  exact_mod_cast h

private theorem factor_nonneg {p : ℕ} (hp : p.Prime) (n : ℕ) : 0 ≤ ordinaryFactor n p :=
  div_nonneg (numerator_nonneg hp n) (by positivity)

private theorem distinct_roots {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hD : ¬p ∣ discriminantPart n) : (fourRoots n p).card = 4 := by
  simp only [discriminantPart,hp.dvd_mul,not_or] at hD
  have hn : (n:ZMod p) ≠ 0 := fun e => hD.1.1 ((ZMod.natCast_eq_zero_iff ..).mp e)
  have hn2 : (n:ZMod p)+2 ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      ((not_congr (ZMod.natCast_eq_zero_iff (n+2) p)).mpr hD.1.2)
  have hn4 : (n:ZMod p)+4 ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      ((not_congr (ZMod.natCast_eq_zero_iff (n+4) p)).mpr hD.2)
  have h₂ : (2:ZMod p) ≠ 0 := by
    have hd : ¬p ∣ 2 := fun e => (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) e)
    exact (not_congr (ZMod.natCast_eq_zero_iff 2 p)).mpr hd
  have h₀ : (0:ZMod p) ≠ -2 := fun e => h₂ (by linear_combination e)
  have h₁ : (-2:ZMod p) ≠ n := fun e => hn2 (by linear_combination -e)
  have h₃ : (-2:ZMod p) ≠ (n:ZMod p)+2 := fun e => hn4 (by linear_combination -e)
  have h₄ : (n:ZMod p) ≠ (n:ZMod p)+2 := fun e => h₂ (by linear_combination -e)
  simp [fourRoots,card_insert_of_notMem,h₀,hn.symm,hn2.symm,h₁,h₃,h₄]

private theorem generic_factor_le_one {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hD : ¬p ∣ discriminantPart n) : ordinaryFactor n p ≤ 1 := by
  let x := (p:ℝ)⁻¹
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  rw [ordinaryFactor,distinct_roots hp hp5 hD,div_le_one (pow_pos (sub_pos.mpr hx1) 4)]
  change 1-(4:ℝ)/p ≤ (1-x)^4
  rw [div_eq_mul_inv]
  change 1-4*x ≤ (1-x)^4
  nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx1.le), sq_nonneg (x^2),sq_nonneg x]

private theorem factor_le_exp {p z : ℕ} (hz : 13 ≤ z) (hzp : z < p) (n : ℕ) :
    ordinaryFactor n p ≤ Real.exp (8/(z:ℝ)) := by
  let x := (p:ℝ)⁻¹
  have hzp' : (z:ℝ) < p := by exact_mod_cast hzp
  have hz' : (13:ℝ) ≤ z := by exact_mod_cast hz
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have h13 : x ≤ 1/13 := by
    simpa only [x,one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<13) (hz'.trans hzp'.le)
  have hv : 0 < 1-x := by linarith
  have hl := gap_exp hx (by linarith : x ≤ 12/13)
  have h₁ : -4*Real.log (1-x) ≤ 8/(z:ℝ) := by
    have hxz : x ≤ 1/(z:ℝ) := by
      simpa only [x,one_div] using one_div_le_one_div_of_le (by linarith : (0:ℝ)<z) hzp'.le
    linarith [mul_le_mul_of_nonneg_right h13 hx,show (8:ℝ)/z=8*(1/z) by ring]
  have hpow : ((1-x)^4)⁻¹ ≤ Real.exp (8/(z:ℝ)) := by
    have he := Real.exp_le_exp.mpr h₁
    rw [show -4*Real.log (1-x) = -(4*Real.log (1-x)) by ring,Real.exp_neg,
      show (4:ℝ) = (4:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hv] at he
    exact he
  apply le_trans _ hpow
  unfold ordinaryFactor
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))

private theorem large_prime_count {N U n : ℕ} (hN : 8 ≤ N) (hU : 0 < U)
    (hn : 0 < n) (hn' : n ≤ 2*N) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, FareyBrun.cut N U < p ∧ p.Prime ∧ p ∣ discriminantPart n) :
    Q.card ≤ 6*U := by
  let z := FareyBrun.cut N U
  have hD : 0 < discriminantPart n := by unfold discriminantPart; positivity
  have hsub : Q ⊆ (discriminantPart n).primeFactors := fun p hp =>
    (hQ p hp).2.1.mem_primeFactors (hQ p hp).2.2 hD.ne'
  have hprod : (z+1)^Q.card ≤ ∏ p ∈ Q, p := by
    calc
      _ = ∏ _p ∈ Q, (z+1) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p hp => Nat.succ_le_of_lt (hQ p hp).1
  have hdiv := (prod_dvd_prod_of_subset Q _ id hsub).trans (Nat.prod_primeFactors_dvd _)
  have hDupper : discriminantPart n ≤ N^6 := by
    have hb : n+4 ≤ N^2 := by nlinarith [Nat.mul_le_mul_right N (by omega : 4 ≤ N)]
    calc
      n*(n+2)*(n+4) ≤ N^2*N^2*N^2 := by gcongr <;> omega
      _ = _ := by ring
  have hcut : N < (z+1)^U := by
    have ht := Nat.lt_floor_add_one ((N:ℝ)^(1/(U:ℝ)))
    have h := pow_lt_pow_left₀ ht (by positivity) hU.ne'
    rw [one_div,Real.rpow_inv_natCast_pow (by positivity) hU.ne'] at h
    dsimp only [z,FareyBrun.cut]
    rw [one_div]
    exact_mod_cast h
  by_contra! h
  have hpow : N^6 < (z+1)^(6*U) := by
    rw [Nat.mul_comm 6 U,pow_mul]
    exact Nat.pow_lt_pow_left hcut (by decide)
  have he := (Nat.pow_le_pow_right (by omega : 0<z+1) h.le).trans
    (hprod.trans ((Nat.le_of_dvd hD hdiv).trans hDupper))
  omega

private theorem primes_mono {z Y : ℕ} (h : z ≤ Y) : FareyBrun.primes z ⊆ FareyBrun.primes Y := by
  intro p hp
  obtain ⟨hI,hp⟩ := mem_filter.mp hp
  have hi := mem_Icc.mp hI
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hi.1,hi.2.trans h⟩,hp⟩

private theorem large_divisor_range {p z Y : ℕ} (h : p ∈ FareyBrun.primes Y \ FareyBrun.primes z) :
    z < p ∧ p.Prime := by
  obtain ⟨hy,hz⟩ := mem_sdiff.mp h
  have hp := (mem_filter.mp hy).2
  exact ⟨lt_of_not_ge (fun hle => hz (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hle⟩,hp⟩)),hp⟩

private theorem masked_series {n z : ℕ} (hz : 13 ≤ z) (h6 : Nat.mod n 6 = 4) (hc : Compatible n) :
    finiteSeries n z ≤ 169 * (localProduct n z / primeSurvival z^4) := by
  let P := FareyBrun.primes z
  let u := fun p : ℕ => 1-((fourRoots n p).card:ℝ)/p
  let mask := fun p : ℕ => (if p=7 then 13 else 1 : ℝ)*(if p=13 then 13 else 1 : ℝ)
  have h7 : 7 ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
  have h13 : 13 ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hz⟩,by decide⟩
  have hm : ∏ p ∈ P, mask p = 169 := by
    simp only [mask,prod_mul_distrib,prod_ite_eq',ite_eq_left h7,ite_eq_left h13]
    norm_num
  have h (p : ℕ) (hp : p ∈ P) : u p ≤ mask p * (1-density n p) := by
    have hw := (weight_bounds (mem_filter.mp hp).2 h6 hc).2.1
    have hu : u p ≤ 1 := sub_le_self _ (by positivity)
    by_cases heq : p=7 ∨ p=13
    · rcases heq with rfl|rfl <;> norm_num [mask] <;> linarith
    · obtain ⟨h₁,h₂⟩ := not_or.mp heq
      simp [u,mask,density,bad,h₁,h₂]
  have hprod := prod_le_prod₀ (s:=P) (fun p hp => numerator_nonneg (mem_filter.mp hp).2 n) h
  rw [prod_mul_distrib,hm] at hprod
  unfold finiteSeries ordinaryFactor
  rw [prod_div_distrib,prod_pow]
  change (∏ p ∈ P, u p)/primeSurvival z^4 ≤ _
  calc
    _ ≤ (169 * localProduct n z) / primeSurvival z^4 :=
      div_le_div_of_nonneg_right hprod (by positivity)
    _ = _ := by ring

private theorem series_upper {N U n Y : ℕ} (hN : 8 ≤ N) (hU : 0 < U) (hn : 0 < n)
    (hn' : n ≤ 2*N) (h6 : Nat.mod n 6 = 4) (hc : Compatible n)
    (hz : 13 ≤ FareyBrun.cut N U) (hzU : 48*U ≤ FareyBrun.cut N U)
    (hzY : FareyBrun.cut N U ≤ Y) :
    finiteSeries n Y ≤ (Real.exp 1 * 169) *
      (localProduct n (FareyBrun.cut N U) / primeSurvival (FareyBrun.cut N U)^4) := by
  let z := FareyBrun.cut N U
  let R := FareyBrun.primes Y \ FareyBrun.primes z
  let Q := R.filter fun p => p ∣ discriminantPart n
  have hcard : Q.card ≤ 6*U := large_prime_count hN hU hn hn' Q (by
    intro p hp
    obtain ⟨hr,hd⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := large_divisor_range hr
    exact ⟨h₁,h₂,hd⟩)
  have htail : ∏ p ∈ R, ordinaryFactor n p ≤ Real.exp 1 := by
    calc
      _ ≤ ∏ p ∈ R, (if p ∈ Q then Real.exp (8/(z:ℝ)) else 1) := by
        apply prod_le_prod₀ (fun p hp => factor_nonneg (large_divisor_range hp).2 n)
        intro p hp
        obtain ⟨hzp,hprime⟩ := large_divisor_range hp
        by_cases hq : p ∈ Q
        · rw [ite_eq_left hq]
          exact factor_le_exp hz hzp n
        · rw [ite_eq_right hq]
          exact generic_factor_le_one hprime (by dsimp only [z] at hzp; omega)
            (fun hd => hq (mem_filter.mpr ⟨hp,hd⟩))
      _ = Real.exp ((Q.card:ℝ)*(8/(z:ℝ))) := by
        rw [prod_ite_mem,inter_eq_right.mpr (filter_subset ..),prod_const,← Real.exp_nat_mul]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [← mul_div_assoc,div_le_one (by exact_mod_cast (by dsimp [z]; omega : 0<z))]
        exact_mod_cast (by dsimp only [z]; omega : Q.card*8 ≤ z)
  have hpos : 0 ≤ finiteSeries n z := prod_nonneg fun p hp => factor_nonneg (mem_filter.mp hp).2 n
  calc
    _ = (∏ p ∈ R, ordinaryFactor n p) * finiteSeries n z := (prod_sdiff (primes_mono hzY)).symm
    _ ≤ Real.exp 1 * (169 * (localProduct n z / primeSurvival z^4)) :=
      mul_le_mul htail (masked_series hz h6 hc) hpos (Real.exp_pos _).le
    _ = _ := by ring

/-- Beyond n+5 the unmasked local factors lie in the unit interval. -/
def singularSeries (n : ℕ) : ℝ := ⨅ j : ℕ, finiteSeries n (n+5+j)

private theorem series_bounded (n : ℕ) : BddBelow (Set.range (fun j : ℕ => finiteSeries n (n+5+j))) :=
  ⟨0,fun _ ⟨_,h⟩ => h ▸ prod_nonneg (fun _ hp => factor_nonneg (mem_filter.mp hp).2 n)⟩

theorem series_converges {n : ℕ} (hn : 0 < n) :
    Filter.Tendsto (fun j : ℕ => finiteSeries n (n+5+j)) Filter.atTop (nhds (singularSeries n)) := by
  apply tendsto_atTop_ciInf _ (series_bounded n)
  intro i j hij
  let P := FareyBrun.primes (n+5+i)
  let Q := FareyBrun.primes (n+5+j)
  have hsub : P ⊆ Q := primes_mono (by omega)
  exact prod_le_prod_of_subset_of_le_one₀ hsub (fun p hp => factor_nonneg (mem_filter.mp hp).2 n)
    (fun p hp ho => by
      obtain ⟨hlt,hp'⟩ := large_divisor_range (mem_sdiff.mpr ⟨hp,ho⟩ : p ∈ Q \ P)
      apply generic_factor_le_one hp' (by omega)
      simp only [discriminantPart,hp'.dvd_mul,not_or]
      exact ⟨⟨fun h => (by omega : ¬p ≤ n) (Nat.le_of_dvd hn h),
        fun h => (by omega : ¬p ≤ n+2) (Nat.le_of_dvd (by omega) h)⟩,
        fun h => (by omega : ¬p ≤ n+4) (Nat.le_of_dvd (by omega) h)⟩)

/-- The central model dominates the completed ordinary singular series, uniformly
in the admissible target and with the cubic masks on opposite summands. -/
theorem model_singular_lower :
    ∃ U₀ : ℕ, 0 < U₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ U : ℕ, U₀ ≤ U → ∀ᶠ N : ℕ in Filter.atTop,
      ∀ n : ℕ, 5*N ≤ 4*n → 4*n ≤ 7*N → Nat.mod n 6 = 4 → Compatible n →
      let m := modelWeight N (FareyBrun.cut N U)
      (N:ℝ)*(1+singularSeries n) ≤ C * convolution (restrictCubes 7 m) (restrictCubes 13 m) n := by
  obtain ⟨U₀,hU₀,c,hc,h⟩ := model_convolution_lower
  let A := Real.exp 1 * 169
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨U₀,hU₀,1/c+32*A,by positivity,?_⟩
  intro U hUmin
  have hU := hU₀.trans_le hUmin
  have hcut := ((tendsto_rpow_atTop (by positivity : (0:ℝ)<1/(U:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ((48*U+13 : ℕ):ℝ)
  filter_upwards [h U hUmin,hcut,Filter.eventually_ge_atTop (8:ℕ)] with N hN hz h8
  intro n hlo hhi h6 hadm
  let z := FareyBrun.cut N U
  let conv := convolution (restrictCubes 7 (modelWeight N z)) (restrictCubes 13 (modelWeight N z)) n
  have hz' : 48*U+13 ≤ z := Nat.le_floor hz
  have hs := (ciInf_le (series_bounded n) z).trans (series_upper (Y:=n+5+z) h8 hU
    (by omega) (by omega) h6 hadm (by omega) (by omega) (by omega))
  change singularSeries n ≤ A * (localProduct n z / primeSurvival z^4) at hs
  obtain ⟨hlin,hrel⟩ := hN n hlo hhi h6 hadm
  change c * N ≤ conv at hlin
  change (N:ℝ) * localProduct n z / (32 * primeSurvival z^4) ≤ conv at hrel
  have h₁ : (N:ℝ) ≤ conv/c := (le_div_iff₀ hc).mpr (by linarith)
  have h₂ : (N:ℝ)*singularSeries n ≤ 32*A*conv := calc
    _ ≤ (N:ℝ) * (A * (localProduct n z / primeSurvival z^4)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (32*A) * ((N:ℝ) * localProduct n z / (32*primeSurvival z^4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrel (by positivity)
  change (N:ℝ)*(1+singularSeries n) ≤ (1/c+32*A)*conv
  rw [div_eq_mul_inv] at h₁
  rw [one_div]
  nlinarith only [h₁,h₂]

end RoughModel

namespace ChenSieve

open Finset

def squareHit (z k : ℕ) : Prop := ∃ p : ℕ, z < p ∧ p.Prime ∧ p^2 ∣ k

/-- A switched triple, with its smallest factor in the indicated interval. -/
def triple (lo hi y k : ℕ) : Prop :=
  ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ lo < a ∧ a ≤ hi ∧
    a ≤ b ∧ y < b ∧ b ≤ c ∧ k = a*b*c

def medium (y k : ℕ) := k.primeFactors.filter (· ≤ y)

def signedWeight (z y k : ℕ) : ℝ :=
  if ∀ p ∈ k.primeFactors, z < p then
    1 - ((medium y k).card : ℝ)/2 - (if triple z y y k then 1/2 else 0) -
      (if triple y k y k then 1 else 0) else 0

private theorem split_factors {k : ℕ} (hk : 2 < k.primeFactorsList.length) :
    ∃ a b c t, k.primeFactorsList = a::b::c::t := by
  cases h : k.primeFactorsList with
  | nil => simp [h] at hk
  | cons a l =>
    cases l with
    | nil => simp [h] at hk
    | cons b l =>
      cases l with
      | nil => simp [h] at hk
      | cons c t => exact ⟨a,b,c,t,rfl⟩

/-- The shifted almost-prime indicator dominates the finite Chen sieve after the
large square divisors are counted. Multiplicities are retained in the indicator. -/
theorem signed_le_indicator {z y k : ℕ} (hk : 0 < k) (hsize : k ≤ z*y^3) :
    signedWeight z y k ≤ (if k.primeFactorsList.length ≤ 2 then 1 else 0) +
      (if squareHit z k then 1 else 0) := by
  have h₁ : 0 ≤ (if triple z y y k then 1/2 else 0 : ℝ) := by split <;> norm_num
  have h₂ : 0 ≤ (if triple y k y k then 1 else 0 : ℝ) := by split <;> norm_num
  have hm : 0 ≤ ((medium y k).card : ℝ) := by positivity
  have hE : 0 ≤ (if squareHit z k then 1 else 0 : ℝ) := by split <;> norm_num
  unfold signedWeight
  split
  next hrough =>
    by_cases hl : k.primeFactorsList.length ≤ 2
    · rw [ite_eq_left hl]
      linarith
    rw [ite_eq_right hl, zero_add]
    by_cases hs : squareHit z k
    · rw [ite_eq_left hs]; linarith
    rw [ite_eq_right hs]
    have hsf : Squarefree k := by
      apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p hp hd
      have hpk := (dvd_mul_right p p).trans hd
      exact hs ⟨p,hrough p (hp.mem_primeFactors hpk hk.ne'),hp,by simpa [sq] using hd⟩
    obtain ⟨a,b,c,t,hf⟩ := split_factors (by omega : 2 < k.primeFactorsList.length)
    have member (p : ℕ) (h : p ∈ a::b::c::t) : p ∈ k.primeFactors :=
      Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (hf ▸ h)
    have ha := member a (by simp)
    have hb := member b (by simp)
    have hc := member c (by simp)
    have hord := (Nat.primeFactorsList_sorted k).pairwise
    rw [hf] at hord
    simp only [List.pairwise_cons] at hord
    have hab : a ≤ b := hord.1 b (by simp)
    have hbc : b ≤ c := hord.2.1 c (by simp)
    have hne : a ≠ b := by
      have hd := hsf.nodup_primeFactorsList
      rw [hf] at hd
      exact fun e => (List.nodup_cons.mp hd).1 (by simp [e])
    by_cases hby : b ≤ y
    · have hpair : ({a,b} : Finset ℕ) ⊆ medium y k := by
        intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · exact mem_filter.mpr ⟨ha,hab.trans hby⟩
        · obtain rfl := mem_singleton.mp hp
          exact mem_filter.mpr ⟨hb,hby⟩
      have hcard : 2 ≤ (medium y k).card := by simpa [hne] using card_le_card hpair
      have hh : (2:ℝ) ≤ (medium y k).card := by exact_mod_cast hcard
      linarith
    have hza := hrough a ha
    have hproduct := Nat.prod_primeFactorsList hk.ne'
    rw [hf] at hproduct
    have ht : t = [] := by
      cases t with
      | nil => rfl
      | cons d ts =>
        have hcd : c ≤ d := hord.2.2.1 d (by simp)
        have hdvd : a*b*c*d ∣ k := ⟨ts.prod, by simpa [Nat.mul_assoc] using hproduct.symm⟩
        have hzlt : z*y^3 < a*b*c*d := calc
          z*y^3 = z*y*y*y := by ring
          _ ≤ z*b*c*d := by gcongr <;> omega
          _ < a*b*c*d := by
            have hbp := (Nat.prime_of_mem_primeFactors hb).pos
            have hcp := (Nat.prime_of_mem_primeFactors hc).pos
            have hdp : 0 < d := by omega
            gcongr
        exact False.elim (hzlt.not_ge ((Nat.le_of_dvd hk hdvd).trans hsize))
    subst t
    have heq : k = a*b*c := by simpa [Nat.mul_assoc] using hproduct.symm
    have hpA := Nat.prime_of_mem_primeFactors ha
    have hpB := Nat.prime_of_mem_primeFactors hb
    have hpC := Nat.prime_of_mem_primeFactors hc
    by_cases hay : a ≤ y
    · have htr : triple z y y k := ⟨a,b,c,hpA,hpB,hpC,hza,hay,hab,by omega,hbc,heq⟩
      rw [ite_eq_left htr]
      have hcard : 0 < (medium y k).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hay⟩⟩
      have hh : (1:ℝ) ≤ (medium y k).card := by exact_mod_cast hcard
      linarith
    · have htr : triple y k y k := ⟨a,b,c,hpA,hpB,hpC,by omega,Nat.le_of_mem_primeFactors ha,
        hab,by omega,hbc,heq⟩
      rw [ite_eq_left htr]
      linarith
  next =>
    split_ifs <;> norm_num

/-- Large square divisors in a positive initial interval have total mass at most M/z. -/
theorem squareHit_card {M z : ℕ} (hz : 0 < z) (hzM : z ≤ M) :
    (((range M.succ).filter fun k => k ≠ 0 ∧ squareHit z k).card : ℝ) ≤ (M:ℝ)/z := by
  let A := fun p : ℕ => (range M.succ).filter fun k => k ≠ 0 ∧ p^2 ∣ k
  have hsub : (range M.succ).filter (fun k => k ≠ 0 ∧ squareHit z k) ⊆
      (Ioc z M).biUnion A := by
    intro k hk
    obtain ⟨hkM,hk₀,p,hzp,hp,hd⟩ := mem_filter.mp hk
    have hpk : p ∣ k := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk₀) hpk
    exact mem_biUnion.mpr ⟨p,mem_Ioc.mpr ⟨hzp,hle.trans (Nat.le_of_lt_succ (mem_range.mp hkM))⟩,
      mem_filter.mpr ⟨hkM,hk₀,hd⟩⟩
  have hcard := (card_le_card hsub).trans (card_biUnion_le (s:=Ioc z M) (t:=A))
  calc
    _ ≤ ∑ p ∈ Ioc z M, ((A p).card : ℝ) := by
      simpa only [Nat.cast_sum] using (Nat.cast_le (α:=ℝ)).mpr hcard
    _ ≤ ∑ p ∈ Ioc z M, (M:ℝ) * ((p:ℝ)^2)⁻¹ := by
      apply sum_le_sum
      intro p _
      rw [show (A p).card = M/(p^2) from Nat.card_multiples' M (p^2)]
      calc
        _ ≤ (M:ℝ)/((p^2:ℕ):ℝ) := Nat.cast_div_le
        _ = _ := by rw [Nat.cast_pow,div_eq_mul_inv]
    _ = (M:ℝ) * ∑ p ∈ Ioc z M, ((p:ℝ)^2)⁻¹ := (mul_sum (Ioc z M) _ (M:ℝ)).symm
    _ ≤ (M:ℝ) * ((z:ℝ)⁻¹-(M:ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub hz.ne' hzM) (by positivity)
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

def chenWeight (N k : ℕ) : ℝ :=
  if N/2 < k ∧ k ≤ N ∧ Chen k then 1 else 0

def switchedWeight (N z y k : ℕ) : ℝ :=
  if N/2 < k ∧ k ≤ N ∧ k.Prime then signedWeight z y (k+2) else 0

private theorem masked_weight_le (N z y d k : ℕ) (hsize : N+2 ≤ z*y^3) :
    restrictCubes d (switchedWeight N z y) k ≤ restrictCubes d (chenWeight N) k +
      (if k ≤ N ∧ squareHit z (k+2) then 1 else 0) := by
  have h₀ : 0 ≤ (if k ≤ N ∧ squareHit z (k+2) then 1 else 0 : ℝ) := by split <;> norm_num
  by_cases hc : Cube d k
  · simp only [restrictCubes, ite_eq_left hc, switchedWeight, chenWeight]
    by_cases hk : N/2 < k ∧ k ≤ N ∧ k.Prime
    · rw [ite_eq_left hk]
      simpa [Chen,hk.1,hk.2.1,hk.2.2] using
        (signed_le_indicator (z:=z) (y:=y) (k:=k+2) (by omega) (by omega))
    · rw [ite_eq_right hk]
      split <;> linarith
  · simpa only [restrictCubes,ite_eq_right hc,zero_add] using h₀

/-- The signed sieve can replace the Chen indicator in convolution with any bounded
nonnegative test, at the cost of the explicitly counted square divisors. -/
theorem switched_convolution {N z y : ℕ} (hz : 0 < z) (hzM : z ≤ N+2)
    (hsize : N+2 ≤ z*y^3) (d n : ℕ) (h : ℕ → ℝ) (H : ℝ)
    (hh : ∀ k, 0 ≤ h k ∧ h k ≤ H) :
    convolution (restrictCubes d (switchedWeight N z y)) h n ≤
      convolution (restrictCubes d (chenWeight N)) h n + (((N+2 : ℕ):ℝ) / z)*H := by
  let S := (range n.succ).filter fun k => k ≤ N ∧ squareHit z (k+2)
  have hS : (S.card:ℝ) ≤ ((N+2 : ℕ):ℝ)/z := by
    apply le_trans _ (squareHit_card hz hzM)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun k => k+2)
    · intro k hk
      obtain ⟨_,hkN,hk'⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_range.mpr (show k+2 < (N+2).succ by omega),
        (by omega : k+2 ≠ 0),hk'⟩
    · intro i _ j _ h; exact Nat.add_right_cancel h
  have herr : (∑ k ∈ range n.succ, if k ≤ N ∧ squareHit z (k+2) then H else 0) =
      (S.card:ℝ)*H := by rw [← sum_filter]; simp [S]
  simp only [convolution,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ ≤ ∑ k ∈ range n.succ, (restrictCubes d (chenWeight N) k * h (n-k) +
        (if k ≤ N ∧ squareHit z (k+2) then H else 0)) := by
      apply sum_le_sum
      intro k _
      have hm := mul_le_mul_of_nonneg_right (masked_weight_le N z y d k hsize) (hh (n-k)).1
      split_ifs at hm ⊢ <;> linarith only [hm,(hh (n-k)).2]
    _ ≤ _ := by
      rw [sum_add_distrib,herr]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hS ((hh 0).1.trans (hh 0).2))

/-- At the one-tenth and eight-twenty-fifths cutoffs the large-square correction
has a power saving, uniformly in the target, cube restriction and test function. -/
theorem switched_convolution_power :
    ∀ᶠ N : ℕ in Filter.atTop,
      let M := N+2
      let z := FareyBrun.cut M 10
      let y := ⌊(M:ℝ)^(8/25:ℝ)⌋₊
      ∀ (d n : ℕ) (h : ℕ → ℝ) (H : ℝ), (∀ k, 0 ≤ h k ∧ h k ≤ H) →
        convolution (restrictCubes d (switchedWeight N z y)) h n ≤
        convolution (restrictCubes d (chenWeight N)) h n + 2*(M:ℝ)^(9/10:ℝ)*H := by
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp (((tendsto_rpow_atTop
    (by norm_num : (0:ℝ)<3/50)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 16)
  filter_upwards [Filter.eventually_ge_atTop T] with N hNT
  dsimp only
  let M := N+2
  let z := FareyBrun.cut M 10
  let y := ⌊(M:ℝ)^(8/25:ℝ)⌋₊
  have hM : (1:ℝ) ≤ M := by exact_mod_cast (by dsimp [M]; omega : 1 ≤ M)
  have hMpos : (0:ℝ) < M := by linarith
  have h₀ : 16 ≤ (M:ℝ)^(3/50:ℝ) := hT M (by dsimp [M]; omega)
  have h₁ : 2 ≤ (M:ℝ)^(1/10:ℝ) := (by norm_num : (2:ℝ) ≤ 16).trans
    (h₀.trans (Real.rpow_le_rpow_of_exponent_le hM (by norm_num)))
  have h₂ : 2 ≤ (M:ℝ)^(8/25:ℝ) :=
    h₁.trans (Real.rpow_le_rpow_of_exponent_le hM (by norm_num))
  have hfloor {x : ℝ} (hx : 2 ≤ x) : x ≤ 2*(⌊x⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hz : (M:ℝ)^(1/10:ℝ) ≤ 2*(z:ℝ) := hfloor h₁
  have hy : (M:ℝ)^(8/25:ℝ) ≤ 2*(y:ℝ) := hfloor h₂
  have hzn : 0 < z := by
    have hpos : 0 < (z:ℝ) := by linarith
    exact_mod_cast hpos
  have hzM := (FareyBrun.cut_le_sqrt M 10 (by dsimp [M]; omega) (by decide)).trans (Nat.sqrt_le_self _)
  have hsize : M ≤ z*y^3 := by
    have h := mul_le_mul hz (pow_le_pow_left₀ (by positivity) hy 3) (by positivity) (by positivity)
    rw [← Real.rpow_mul_natCast hMpos.le, ← Real.rpow_add hMpos,
      show (1/10:ℝ)+8/25*(3:ℕ) = 1+3/50 by norm_num, Real.rpow_add hMpos, Real.rpow_one] at h
    exact_mod_cast (by nlinarith only [h,mul_le_mul_of_nonneg_left h₀ hMpos.le] :
      (M:ℝ) ≤ (z:ℝ)*(y:ℝ)^3)
  have htail : (M:ℝ)/z ≤ 2*(M:ℝ)^(9/10:ℝ) := by
    rw [div_le_iff₀ (by exact_mod_cast hzn : (0:ℝ) < z)]
    have h := mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ (M:ℝ)^(9/10:ℝ))
    rw [← Real.rpow_add hMpos, show (9/10:ℝ)+1/10=1 by norm_num, Real.rpow_one] at h
    linarith
  intro d n h H hh
  exact (switched_convolution hzn hzM hsize d n h H hh).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right htail ((hh 0).1.trans (hh 0).2)))

open MeasureTheory Set

/-- Primitive that occurs in the upper linear sieve for parameters between three and five. -/
def sievePrimitive (s : ℝ) : ℝ := ∫ u in (2:ℝ)..s, Real.log (u-1)/u

def normalizedUpperFactor (s : ℝ) : ℝ := (1+sievePrimitive (max 2 (s-1)))/s

def normalizedLowerAtFive : ℝ := (Real.log 4+∫ v in (3:ℝ)..4, sievePrimitive (v-1)/v)/5

def tripleIntegral : ℝ := ∫ t in (1/10:ℝ)..(1/3:ℝ),
  ∫ u in (1/3:ℝ)..((1-t)/2), 1/(t*u*(1-t-u))

private theorem primitive_continuous : ContinuousOn sievePrimitive (Set.Ici 2) := by
  let h := fun u : ℝ => Real.log (max 2 u-1)/(max 2 u)
  have hh : Continuous h := by
    have hm : Continuous (fun u : ℝ => max 2 u) := continuous_const.max continuous_id
    exact ((hm.sub continuous_const).log (fun u => by
      change max 2 u-1 ≠ 0
      linarith [le_max_left (2:ℝ) u])).div hm (fun u => ne_of_gt
        (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_max_left _ _)))
  have hJ := intervalIntegral.continuous_primitive (μ:=volume) (fun a b => hh.intervalIntegrable a b) 2
  apply hJ.continuousOn.congr
  intro s hs
  change (∫ u in 2..s, Real.log (u-1)/u) = ∫ u in 2..s, h u
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hs]
  intro u hu
  simp only [h,max_eq_right hu.1]

private theorem primitive_bounds {s : ℝ} (hs : 2 ≤ s) : 0 ≤ sievePrimitive s ∧ sievePrimitive s ≤  (s-2)^2/4 := by
  have hcont : ContinuousOn (fun u : ℝ => Real.log (u-1)/u) (Set.Icc 2 s) := by
    apply (Real.continuousOn_log.comp (continuous_id.sub continuous_const).continuousOn ?_).div continuousOn_id
    · intro u hu
      change u ≠ 0
      linarith [hu.1]
    · intro u hu
      change u-1 ≠ 0
      linarith [hu.1]
  have hlin : Continuous (fun u : ℝ => (u-2)/2) := by fun_prop
  have hm := intervalIntegral.integral_mono_on (μ:=volume) hs (ContinuousOn.intervalIntegrable_of_Icc hs hcont)
    (hlin.intervalIntegrable 2 s) (fun u hu => by
      have hupos : 0 < u := by linarith [hu.1]
      have hu' : 0 < u-1 := by linarith [hu.1]
      apply (div_le_iff₀ hupos).mpr
      nlinarith [Real.log_le_sub_one_of_pos hu',sq_nonneg (u-2)])
  refine ⟨intervalIntegral.integral_nonneg hs (fun u hu => div_nonneg
    (Real.log_nonneg (by linarith [hu.1])) (by linarith [hu.1])),hm.trans_eq ?_⟩
  have hd (u : ℝ) (_ : u ∈ Set.uIcc 2 s) : HasDerivAt (fun v : ℝ => (v-2)^2/4) ((u-2)/2) u := by
    convert ((((hasDerivAt_id u).sub_const 2).pow 2).div_const 4) using 1
    · rfl
    · change (u-2)/2 = (2*(u-2)^(2-1)*1)/4
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hlin.intervalIntegrable ..)]
  ring

private theorem medium_base :
    (∫ t in (1/10:ℝ)..(1/3:ℝ), 1/(2*t*(5-10*t))) = Real.log 8/10 := by
  let f := fun t : ℝ => (Real.log t-Real.log (5-10*t))/10
  have hn (t : ℝ) (ht : t ∈ Set.Icc (1/10:ℝ) (1/3:ℝ)) : 0 < t ∧ 0 < 5-10*t := by
    constructor <;> linarith [ht.1,ht.2]
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (1/10:ℝ) (1/3:ℝ)) : HasDerivAt f (1/(2*t*(5-10*t))) t := by
    rw [Set.uIcc_of_le (by norm_num)] at ht
    obtain ⟨h1,h2⟩ := hn t ht
    convert ((((hasDerivAt_id t).log h1.ne').sub
      (((hasDerivAt_const t (5:ℝ)).sub ((hasDerivAt_id t).const_mul 10)).log h2.ne')).div_const 10) using 1
    · rfl
    · change 1/(2*t*(5-10*t)) = (1/t-(0-10*1)/(5-10*t))/10
      have h2' : 5-t*10 ≠ 0 := by linarith
      field_simp [h1.ne', h2.ne',h2']; ring
  have hi : IntervalIntegrable (fun t : ℝ => 1/(2*t*(5-10*t))) volume (1/10) (1/3) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    refine (continuousOn_const (c:=1)).div (g:=fun t : ℝ => 2*t*(5-10*t)) (by fun_prop) ?_
    intro t ht
    exact (mul_pos (mul_pos (by norm_num) (hn t ht).1) (hn t ht).2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  dsimp only [f]
  rw [←Real.log_div (by norm_num) (by norm_num),←Real.log_div (by norm_num) (by norm_num),←sub_div,
    ←Real.log_div (by norm_num) (by norm_num)]
  norm_num

private theorem switched_inner (t : ℝ) (ht : t ∈ Set.Icc (1/10:ℝ) (1/3:ℝ)) :
    (∫ u in (1/3:ℝ)..((1-t)/2), 1/(t*u*(1-t-u))) = Real.log (2-3*t)/(t*(1-t)) := by
  let f := fun u : ℝ => (Real.log u-Real.log (1-t-u))/(t*(1-t))
  have ha : (1/3:ℝ) ≤ (1-t)/2 := by linarith [ht.2]
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 : 0 < 1-t := by linarith [ht.2]
  have hn (u : ℝ) (hu : u ∈ Set.Icc (1/3:ℝ) ((1-t)/2)) : 0 < u ∧ 0 < 1-t-u := by
    constructor <;> linarith [hu.1,hu.2]
  have hd (u : ℝ) (hu : u ∈ Set.uIcc (1/3:ℝ) ((1-t)/2)) : HasDerivAt f (1/(t*u*(1-t-u))) u := by
    rw [Set.uIcc_of_le ha] at hu
    obtain ⟨h1,h2⟩ := hn u hu
    convert ((((hasDerivAt_id u).log h1.ne').sub
      (((hasDerivAt_const u (1-t)).sub (hasDerivAt_id u)).log h2.ne')).div_const (t*(1-t))) using 1
    · rfl
    · change 1/(t*u*(1-t-u)) = (1/u-(0-1)/(1-t-u))/(t*(1-t))
      field_simp
      ring
  have hi : IntervalIntegrable (fun u : ℝ => 1/(t*u*(1-t-u))) volume (1/3) ((1-t)/2) := by
    apply ContinuousOn.intervalIntegrable_of_Icc ha
    refine (continuousOn_const (c:=1)).div (g:=fun u : ℝ => t*u*(1-t-u)) (by fun_prop) ?_
    intro u hu
    exact (mul_pos (mul_pos ht0 (hn u hu).1) (hn u hu).2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  dsimp only [f]
  rw [show 1-t-(1-t)/2=(1-t)/2 by ring,sub_self,zero_div,zero_sub,←neg_div,neg_sub,
    ←Real.log_div (by linarith [ht.2]) (by norm_num)]
  congr 2
  ring

private theorem medium_correction :
    (∫ t in (1/10:ℝ)..(1/5:ℝ), sievePrimitive (4-10*t)/(2*t*(5-10*t))) ≤ 1/96 := by
  let R := fun t : ℝ => (5/16)*(2-10*t)^2
  have hc : Continuous R := by dsimp only [R]; fun_prop
  have hf : ContinuousOn (fun t : ℝ => sievePrimitive (4-10*t)/(2*t*(5-10*t))) (Set.Icc (1/10:ℝ) (1/5)) := by
    have hcomp : ContinuousOn (fun t : ℝ => sievePrimitive (4-10*t)) (Set.Icc (1/10:ℝ) (1/5)) := by
      apply primitive_continuous.comp' (f:=fun t : ℝ => 4-10*t) (by fun_prop)
      intro t ht
      change 2 ≤ 4-10*t
      linarith [ht.2]
    exact hcomp.div (g:=fun t : ℝ => 2*t*(5-10*t)) (by fun_prop) (fun t ht =>
      (mul_pos (mul_pos (by norm_num) (by linarith [ht.1])) (by linarith [ht.2])).ne')
  have hle (t : ℝ) (ht : t ∈ Set.Icc (1/10:ℝ) (1/5:ℝ)) :
      sievePrimitive (4-10*t)/(2*t*(5-10*t)) ≤ R t := by
    have hs : 2 ≤ 4-10*t := by linarith [ht.2]
    have hb := (primitive_bounds hs).2
    have hp : 0 ≤ (t-1/10)*(2/5-t) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
    have hd : 4/5 ≤ 2*t*(5-10*t) := by nlinarith only [hp]
    apply (div_le_iff₀ (by linarith : 0 < 2*t*(5-10*t))).mpr
    dsimp only [R]
    nlinarith only [hb,mul_le_mul_of_nonneg_left hd (sq_nonneg (2-10*t))]
  have h := intervalIntegral.integral_mono_on (by norm_num : (1/10:ℝ)≤1/5)
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hf) (hc.intervalIntegrable (μ:=volume) ..) hle
  apply h.trans_eq
  have hd (t : ℝ) (_ : t ∈ Set.uIcc (1/10:ℝ) (1/5)) :
      HasDerivAt (fun u : ℝ => -(2-10*u)^3/96) (R t) t := by
    convert (((((hasDerivAt_const t (2:ℝ)).sub ((hasDerivAt_id t).const_mul 10)).pow 3).neg).div_const 96) using 1
    · rfl
    · change (5/16)*(2-10*t)^2 = -(3*(2-10*t)^(3-1)*(0-10*1))/96
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable ..)]
  norm_num

private theorem upper_medium_bound :
    (∫ t in (1/10:ℝ)..(1/3:ℝ), normalizedUpperFactor (5-10*t)/(2*t)) ≤
      Real.log 8/10+1/96 := by
  let base := fun t : ℝ => 1/(2*t*(5-10*t))
  let J := fun t : ℝ => sievePrimitive (max 2 ((5-10*t)-1))
  let I := fun t : ℝ => J t/(2*t*(5-10*t))
  have hJ : Continuous J := continuousOn_univ.mp
    (primitive_continuous.comp' (f:=fun t : ℝ => max 2 ((5-10*t)-1)) (by fun_prop)
      (fun t _ => (show (2:ℝ) ≤ max 2 ((5-10*t)-1) from le_max_left _ _)))
  have hints (a b : ℝ) (ha : 1/10 ≤ a) (hb : b ≤ 1/3) (hab : a ≤ b) :
      IntervalIntegrable base volume a b ∧ IntervalIntegrable I volume a b := by
    have hne (t : ℝ) (ht : t ∈ Set.Icc a b) : 2*t*(5-10*t) ≠ 0 :=
      (mul_pos (mul_pos (by norm_num) (by linarith [ht.1])) (by linarith [ht.2])).ne'
    have hd : ContinuousOn (fun t : ℝ => 2*t*(5-10*t)) (Set.Icc a b) := by fun_prop
    exact ⟨ContinuousOn.intervalIntegrable_of_Icc hab (continuousOn_const.div hd hne),
      ContinuousOn.intervalIntegrable_of_Icc hab (hJ.continuousOn.div hd hne)⟩
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hints (1/10) (1/5) (by norm_num) (by norm_num) (by norm_num)).2
    (hints (1/5) (1/3) (by norm_num) (by norm_num) (by norm_num)).2
  have hlarge : (∫ t in (1/5:ℝ)..(1/3:ℝ), I t) = 0 := by
    calc
      _ = ∫ _t in (1/5:ℝ)..(1/3:ℝ), (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le (by norm_num)]
        intro t ht
        have h : (5-10*t)-1 ≤ 2 := by linarith [ht.1]
        dsimp only [I,J]
        rw [max_eq_left h]
        simp [sievePrimitive]
      _ = 0 := by simp
  have hsmall : (∫ t in (1/10:ℝ)..(1/5:ℝ), I t) ≤ 1/96 := by
    apply le_trans _ medium_correction
    apply le_of_eq
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by norm_num)]
    intro t ht
    have h : 2 ≤ (5-10*t)-1 := by linarith [ht.2]
    dsimp only [I,J]
    rw [max_eq_right h,show (5-10*t)-1=4-10*t by ring]
  have he : (∫ t in (1/10:ℝ)..(1/3:ℝ), normalizedUpperFactor (5-10*t)/(2*t)) =
      ∫ t in (1/10:ℝ)..(1/3:ℝ), base t+I t := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [normalizedUpperFactor,base,I,J]
    simp only [div_eq_mul_inv,mul_inv_rev,add_mul,one_mul]
    ring
  rw [he,intervalIntegral.integral_add (hints _ _ le_rfl le_rfl (by norm_num)).1
    (hints _ _ le_rfl le_rfl (by norm_num)).2,←hi,hlarge,add_zero]
  exact add_le_add medium_base.le hsmall

private theorem triple_integral_upper :
    tripleIntegral ≤ (5/4)*Real.log 2-(1/2)*Real.log 3+2/9 := by
  let a : ℝ := 1/10
  let b : ℝ := 1/3
  let j := fun t : ℝ => Real.log (2-3*t)/(t*(1-t))
  let g := fun t : ℝ => (3/4-2*t)/(t*(1-t))
  let f := fun t : ℝ => (3/4)*Real.log t+(5/4)*Real.log (1-t)
  have hab : a ≤ b := by norm_num [a,b]
  have hpos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0<t ∧ 0<1-t ∧ 0<2-3*t := by
    have h0 := ht.1
    have h1 := ht.2
    dsimp only [a,b] at h0 h1
    constructor <;> [skip; constructor] <;> linarith
  have hne (t : ℝ) (ht : t ∈ Set.Icc a b) : t*(1-t) ≠ 0 := (mul_pos (hpos t ht).1 (hpos t ht).2.1).ne'
  have hj : IntervalIntegrable j volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    have hlog : ContinuousOn (fun t : ℝ => Real.log (2-3*t)) (Set.Icc a b) := by
      apply (show ContinuousOn (fun t : ℝ => 2-3*t) (Set.Icc a b) by fun_prop).log
      exact fun t ht => (hpos t ht).2.2.ne'
    exact hlog.div (g:=fun t : ℝ => t*(1-t)) (by fun_prop) hne
  have hg : IntervalIntegrable g volume a b := ContinuousOn.intervalIntegrable_of_Icc hab
    ((show ContinuousOn (fun t : ℝ => 3/4-2*t) (Set.Icc a b) by fun_prop).div
      (g:=fun t : ℝ => t*(1-t)) (by fun_prop) hne)
  have hlog : Real.log (3/2) ≤ 5/12 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith [Real.log_three_lt_d9,Real.log_two_gt_d9]
  have hle (t : ℝ) (ht : t ∈ Set.Icc a b) : j t ≤ g t := by
    obtain ⟨h0,h1,h2⟩ := hpos t ht
    apply div_le_div_of_nonneg_right _ (mul_pos h0 h1).le
    have h := Real.log_le_sub_one_of_pos (div_pos h2 (by norm_num : (0:ℝ)<3/2))
    rw [Real.log_div h2.ne' (by norm_num)] at h
    linarith
  have hd (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt f (g t) t := by
    rw [Set.uIcc_of_le hab] at ht
    obtain ⟨h0,h1,_⟩ := hpos t ht
    convert ((((hasDerivAt_id t).log h0.ne').const_mul (3/4:ℝ)).add
      ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).log h1.ne').const_mul (5/4:ℝ))) using 1
    · rfl
    · change (3/4-2*t)/(t*(1-t)) = (3/4)*(1/t)+(5/4)*((0-1)/(1-t))
      field_simp
      ring
  have hv : f b-f a = (3/4)*Real.log (10/3)+(5/4)*Real.log (20/27) := calc
    _ = (3/4)*(Real.log b-Real.log a)+(5/4)*(Real.log (1-b)-Real.log (1-a)) := by dsimp only [f]; ring
    _ = _ := by
      dsimp only [a,b]
      rw [←Real.log_div (by norm_num) (by norm_num),←Real.log_div (by norm_num) (by norm_num)]
      norm_num
  have hten : Real.log (10/9) ≤ 1/9 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10/9)
    linarith
  have hten' : Real.log (10/3) ≤ Real.log 3+1/9 := by
    rw [show (10/3:ℝ)=3*(10/9) by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hratio : Real.log (20/27) ≤ Real.log 2-Real.log 3+1/9 := by
    rw [show (20/27:ℝ)=(2/3)*(10/9) by norm_num,Real.log_mul (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num)]
    linarith
  calc
    _ = ∫ t in a..b, j t := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hab]
      exact fun t ht => switched_inner t ht
    _ ≤ ∫ t in a..b, g t := intervalIntegral.integral_mono_on hab hj hg hle
    _ = f b-f a := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg
    _ ≤ _ := by rw [hv]; linarith

/-- Strict margin for the continuous main terms at the Chen switching boundary.
The double integral is over both logarithmic prime factors in their ordered range. -/
theorem continuous_chen_margin :
    (1/250:ℝ) ≤ normalizedLowerAtFive -
      (∫ t in (1/10:ℝ)..(1/3:ℝ), normalizedUpperFactor (5-10*t)/(2*t)) -
      (3/10)*normalizedUpperFactor 3*tripleIntegral := by
  have hu : normalizedUpperFactor 3 = 1/3 := by norm_num [normalizedUpperFactor,sievePrimitive]
  have hl : Real.log 4/5 ≤ normalizedLowerAtFive := by
    have hp : 0 ≤ ∫ v in (3:ℝ)..4, sievePrimitive (v-1)/v :=
      intervalIntegral.integral_nonneg (by norm_num) (fun v hv => div_nonneg
        (primitive_bounds (by linarith [hv.1])).1 (by linarith [hv.1]))
    dsimp only [normalizedLowerAtFive]
    linarith
  have h4 : Real.log 4=2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have h8 : Real.log 8=3*Real.log 2 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]; norm_num
  have hmid := upper_medium_bound
  rw [h4] at hl
  rw [h8] at hmid
  rw [hu]
  linarith only [hl,hmid,triple_integral_upper,Real.log_two_lt_d9,Real.log_three_gt_d9]

open MathlibNt.SieveTheory MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

private theorem upper_factor_eq {s : ℝ} (hs : 1 < s) (hs5 : s ≤ 5) :
    suzukiContinuousUpperFactor s = suzukiLowerSieveAmplitude*normalizedUpperFactor s := by
  by_cases hs3 : s ≤ 3
  · have h := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub jr1965Section13HatSourceContract hs hs3
    unfold suzukiContinuousUpperFactor normalizedUpperFactor
    rw [max_eq_left (by linarith),sievePrimitive,intervalIntegral.integral_same,add_zero]
    field_simp
    linarith
  · rw [suzukiContinuousUpperFactor_eq_second_source_formula jr1965Section13HatSourceContract (by linarith) hs5]
    unfold normalizedUpperFactor
    rw [max_eq_right (by linarith)]
    dsimp only [sievePrimitive]
    ring

private theorem lower_five_eq :
    suzukiContinuousLowerFactor 5 = suzukiLowerSieveAmplitude*normalizedLowerAtFive := by
  let g := fun v : ℝ => v⁻¹+sievePrimitive (v-1)/v
  have hshift : (∫ x in (4:ℝ)..5, (x-1)⁻¹*(1+sievePrimitive (x-2))) = ∫ v in (3:ℝ)..4, g v := calc
    _ = ∫ x in (4:ℝ)..5, g (x-1) := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [g]
      rw [show x-1-1=x-2 by ring]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_right]
      norm_num
  have hj : ContinuousOn (fun v : ℝ => sievePrimitive (v-1)) (Set.Icc 3 4) :=
    primitive_continuous.comp' (f:=fun v : ℝ => v-1) (by fun_prop) (fun v hv =>
      (show 2≤v-1 by linarith [hv.1]))
  have hn (v : ℝ) (hv : v ∈ Set.Icc 3 4) : v ≠ 0 := by linarith [hv.1]
  have hl := ContinuousOn.intervalIntegrable_of_Icc (μ:=volume) (by norm_num : (3:ℝ)≤4) (continuousOn_id.inv₀ hn)
  have hr := ContinuousOn.intervalIntegrable_of_Icc (μ:=volume) (by norm_num : (3:ℝ)≤4) (hj.div continuousOn_id hn)
  change IntervalIntegrable (fun v : ℝ => v⁻¹) volume 3 4 at hl
  change IntervalIntegrable (fun v : ℝ => sievePrimitive (v-1)/v) volume 3 4 at hr
  have hsplit : (∫ v in (3:ℝ)..4, g v) = Real.log (4/3) + ∫ v in (3:ℝ)..4, sievePrimitive (v-1)/v := by
    unfold g
    rw [intervalIntegral.integral_add hl hr,integral_inv_of_pos (by norm_num) (by norm_num)]
  rw [suzukiContinuousLowerFactor_eq_second_source_formula jr1965Section13HatSourceContract (by norm_num) (by norm_num)]
  change suzukiLowerSieveAmplitude/5*(Real.log 3+∫ x in (4:ℝ)..5, (x-1)⁻¹*(1+sievePrimitive (x-2)))=_
  rw [hshift,hsplit,Real.log_div (by norm_num) (by norm_num)]
  dsimp only [normalizedLowerAtFive]
  ring

/-- Positive margin for the actual Suzuki linear-sieve factors of the verified library. -/
theorem chen_main_term_margin :
    0 < suzukiLowerSieveAmplitude/250 ∧
    suzukiLowerSieveAmplitude/250 ≤ suzukiContinuousLowerFactor 5 -
      (∫ t in (1/10:ℝ)..(1/3:ℝ), suzukiContinuousUpperFactor (5-10*t)/(2*t)) -
      (3/10)*suzukiContinuousUpperFactor 3*tripleIntegral := by
  have hp : 0 < suzukiLowerSieveAmplitude := by
    unfold suzukiLowerSieveAmplitude
    have hh : 0 ≤ ∑' k : ℕ, suzukiLayer 1 2 (2*k+1) 3 := tsum_nonneg suzuki_oddLayer_at_three_nonneg
    linarith
  have hi : (∫ t in (1/10:ℝ)..(1/3:ℝ), suzukiContinuousUpperFactor (5-10*t)/(2*t)) =
      suzukiLowerSieveAmplitude*∫ t in (1/10:ℝ)..(1/3:ℝ), normalizedUpperFactor (5-10*t)/(2*t) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by norm_num)]
    intro t ht
    dsimp only
    rw [upper_factor_eq (s:=5-10*t) (by linarith [ht.2]) (by linarith [ht.1])]
    ring
  refine ⟨by positivity,?_⟩
  rw [lower_five_eq,hi,upper_factor_eq (by norm_num : (1:ℝ)<3) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left continuous_chen_margin hp.le]

open Finset MathlibNt.SieveTheory.LinearSieve

def lowerRosserSum (z D n : ℕ) : ℝ :=
  ∑ d ∈ (n.gcd (primorial z)).divisors, lowerRosserWeight (primorial z) D d

def upperRosserSum (z D n : ℕ) : ℝ :=
  ∑ d ∈ (n.gcd (primorial z)).divisors, upperRosserWeight (primorial z) D d

private theorem primorial_range (z D : ℕ) (hz : z < D) :
    ∀ p ∈ (primorial z).primeFactors, p < D := by
  intro p hp
  exact ((Nat.prime_of_mem_primeFactors hp).dvd_primorial_iff.mp (Nat.dvd_of_mem_primeFactors hp)).trans_lt hz

private theorem rosser_limits {z D : ℕ} (hz : z < D) (hD : 1 < D) (n : ℕ) :
    lowerRosserSum z D n ≤ (if n.Coprime (primorial z) then (1:ℝ) else 0) ∧
    (if n.Coprime (primorial z) then (1:ℝ) else 0) ≤ upperRosserSum z D n := by
  have hp := squarefree_primorial z
  have h0 := (primorial_pos z).ne'
  exact ⟨lowerRosserWeight_divisor_sum (lowerRosserWeight_certificate hp h0 (primorial_range z D hz))
    (Nat.gcd_dvd_right n _),upperRosserWeight_divisor_sum (upperRosserWeight_certificate hp h0 hD
    (primorial_range z D hz)) (Nat.gcd_dvd_right n _)⟩

private theorem rough_primorial {n z : ℕ} (hn : n ≠ 0) :
    (∀ p ∈ n.primeFactors, z < p) ↔ n.Coprime (primorial z) := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨p,hp,hpn,hpz⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact (not_lt_of_ge (hp.dvd_primorial_iff.mp hpz)) (h p (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩))
  · intro h p hp
    by_contra! hs
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Nat.prime_of_mem_primeFactors hp,Nat.dvd_of_mem_primeFactors hp,
      (Nat.prime_of_mem_primeFactors hp).dvd_primorial_iff.mpr hs⟩) h

def tripleLoss (z y n : ℕ) : ℝ :=
  (if triple z y y n then 1/2 else 0)+(if triple y n y n then 1 else 0)

private theorem tripleLoss_nonneg (z y n : ℕ) : 0 ≤ tripleLoss z y n := by
  unfold tripleLoss
  split_ifs <;> norm_num

def mediumRosserSum (z y D n : ℕ) : ℝ :=
  ∑ p ∈ (medium y n).filter (fun p => z < p), upperRosserSum z (D/p) n

private theorem rosser_signed_le (z y D n : ℕ) (hn : n ≠ 0) (hz : 0 < z) (hD : z < D)
    (hlevel : (z+1)*y ≤ D) :
    lowerRosserSum z D n - mediumRosserSum z y D n/2 - tripleLoss z y n ≤ signedWeight z y n := by
  let I : ℝ := if n.Coprime (primorial z) then 1 else 0
  have hlow : lowerRosserSum z D n ≤ I := (rosser_limits hD (by omega) n).1
  have hmed : ((medium y n).card:ℝ)*I ≤ mediumRosserSum z y D n := calc
    _ = ∑ _p ∈ (medium y n).filter (fun p => z < p), I := by
      by_cases hc : n.Coprime (primorial z)
      · have he : (medium y n).filter (fun p => z < p) = medium y n :=
          filter_eq_self.mpr (fun p hp => (rough_primorial hn).mpr hc p (mem_filter.mp hp).1)
        simp [he]
      · simp [I,hc]
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpn,hpy⟩ := mem_filter.mp (mem_filter.mp hp).1
      have hprime := Nat.prime_of_mem_primeFactors hpn
      have hd : z+1 ≤ D/p := (Nat.le_div_iff_mul_le hprime.pos).mpr ((Nat.mul_le_mul_left (z+1) hpy).trans hlevel)
      exact (rosser_limits (by omega : z < D/p) (by omega) n).2
  unfold signedWeight
  by_cases h : ∀ p ∈ n.primeFactors, z < p
  · have hI : I=1 := ite_eq_left ((rough_primorial hn).mp h)
    rw [ite_eq_left h]
    rw [hI,mul_one] at hmed
    rw [hI] at hlow
    unfold tripleLoss
    linarith
  · have hI : I=0 := ite_eq_right (fun hc => h ((rough_primorial hn).mpr hc))
    rw [ite_eq_right h]
    rw [hI,mul_zero] at hmed
    rw [hI] at hlow
    linarith [tripleLoss_nonneg z y n]

/-- The lower prime term, its family of medium-prime upper sieves with individual
levels, and both switched triple terms in a single finite weight. -/
def rosserChenWeight (N z y W D k : ℕ) : ℝ :=
  if N/2 < k ∧ k ≤ N then
    (if k.Prime then lowerRosserSum z D (k+2)-mediumRosserSum z y D (k+2)/2 else 0) -
    upperRosserSum W D k * tripleLoss z y (k+2)
  else 0

theorem rosser_weight_le_switched {N z y W D : ℕ} (hz : 0 < z) (hD : z < D)
    (hlevel : (z+1)*y ≤ D) (hW : W < D) (hwin : W ≤ N/2) (k : ℕ) :
    rosserChenWeight N z y W D k ≤ switchedWeight N z y k := by
  unfold rosserChenWeight switchedWeight
  by_cases h : N/2 < k ∧ k ≤ N
  · rw [ite_eq_left h]
    by_cases hp : k.Prime
    · rw [ite_eq_left hp,ite_eq_left ⟨h.1,h.2,hp⟩]
      have hcop : k.Coprime (primorial W) := hp.coprime_iff_not_dvd.mpr
        (fun hd => (not_le_of_gt (hwin.trans_lt h.1)) (hp.dvd_primorial_iff.mp hd))
      have hup := (rosser_limits hW (by omega : 1<D) k).2
      rw [ite_eq_left hcop] at hup
      have hneg := mul_le_mul_of_nonneg_right hup (tripleLoss_nonneg z y (k+2))
      rw [one_mul] at hneg
      exact (sub_le_sub_left hneg _).trans (rosser_signed_le z y D (k+2) (by omega) hz hD hlevel)
    · rw [ite_eq_right hp,ite_eq_right (fun hh => hp hh.2.2)]
      have hup := (rosser_limits hW (by omega : 1<D) k).2
      have hnon : 0 ≤ upperRosserSum W D k := (by split_ifs <;> norm_num : (0:ℝ)≤
        (if k.Coprime (primorial W) then 1 else 0)).trans hup
      exact sub_nonpos.mpr (mul_nonneg hnon (tripleLoss_nonneg ..))
  · rw [ite_eq_right h,ite_eq_right (fun hh => h ⟨hh.1,hh.2.1⟩)]

private theorem rosser_switched_convolution {N z y W D : ℕ} (hz : 0<z) (hD : z<D)
    (hlevel : (z+1)*y≤D) (hW : W<D) (hwin : W≤N/2) (d n : ℕ) (h : ℕ → ℝ) (hh : ∀ k, 0≤h k) :
    convolution (restrictCubes d (rosserChenWeight N z y W D)) h n ≤
      convolution (restrictCubes d (switchedWeight N z y)) h n := by
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_right _ (hh t.2)
  by_cases hcube : Cube d t.1
  · simp only [restrictCubes,ite_eq_left hcube]
    exact rosser_weight_le_switched hz hD hlevel hW hwin t.1
  · simp only [restrictCubes,ite_eq_right hcube,le_refl]

/-- The full finite divisor weight transfers through the one-sided convolution
for every nonnegative test, with only the large-square correction. -/
theorem rosser_chen_convolution {N z y W D : ℕ} (hz : 0 < z) (hzN : z ≤ N+2) (hD : z < D)
    (hlevel : (z+1)*y ≤ D) (hW : W < D) (hwin : W ≤ N/2) (hsize : N+2 ≤ z*y^3)
    (d n : ℕ) (h : ℕ → ℝ) (H : ℝ) (hh : ∀ k, 0 ≤ h k ∧ h k ≤ H) :
    convolution (restrictCubes d (rosserChenWeight N z y W D)) h n ≤
      convolution (restrictCubes d (chenWeight N)) h n + ((N+2:ℕ):ℝ)/z*H := by
  exact (rosser_switched_convolution hz hD hlevel hW hwin d n h (fun k => (hh k).1)).trans
    (switched_convolution hz hzN hsize d n h H hh)

open Filter MathlibNt.SieveTheory.SwitchingPrinciple

private def progressionSieve (P : ℕ) (hP : Squarefree P) (hodd : P.Coprime 2) : BoundingSieve where
  support := ((range P).filter (fun a => a.Coprime P)).image (fun a => a+2)
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights _ := 1
  weights_nonneg _ := zero_le_one
  totalMass := P.totient
  nu := GoldbachRoughFifth.progressionDensity
  nu_mult := GoldbachRoughFifth.progressionDensity_mult
  nu_pos_of_prime p hp _ := by
    rw [GoldbachRoughFifth.progressionDensity_prime hp]
    have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    positivity
  nu_lt_one_of_prime p hp hd := by
    have h2 : p ≠ 2 := fun he => (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hodd.symm (he ▸ hd)
    have h : (2:ℝ) < p := by exact_mod_cast (by have := hp.two_le; omega : 2 < p)
    rw [GoldbachRoughFifth.progressionDensity_prime hp]
    apply (div_lt_iff₀ (by linarith)).mpr
    linarith

private theorem progression_dimension :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ P : ℕ, ∀ hP : Squarefree P, ∀ ho : P.Coprime 2,
      HasDimensionOneLocalProductBound (progressionSieve P hP ho) K := by
  obtain ⟨J,hJ,hbound⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 J,le_max_left ..,?_⟩
  intro P hP ho a b ha hab
  let A := P.primeFactors.filter (fun p : ℕ => a ≤ (p:ℝ) ∧ (p:ℝ) < b)
  have hp (p : ℕ) (hm : p ∈ A) : p.Prime ∧ 2 < p := by
    have hmem := (mem_filter.mp hm).1
    have hp := Nat.prime_of_mem_primeFactors hmem
    have hn : p ≠ 2 := fun he => Nat.prime_two.coprime_iff_not_dvd.mp ho.symm (he ▸ Nat.dvd_of_mem_primeFactors hmem)
    exact ⟨hp,lt_of_le_of_ne hp.two_le hn.symm⟩
  change (∏ p ∈ A, (1-GoldbachRoughFifth.progressionDensity p)⁻¹) ≤ _
  calc
    _ = ∏ p ∈ A, (1-1/((p:ℝ)-1))⁻¹ :=
      prod_congr rfl (fun p hm => by rw [GoldbachRoughFifth.progressionDensity_prime (hp p hm).1])
    _ ≤ Real.log b/Real.log a*(1+J/Real.log a) := hbound A hp a b ha hab (fun _ hm => (mem_filter.mp hm).2)
    _ ≤ _ := by
      have hla := Real.log_pos (by linarith : 1<a)
      have hlb := Real.log_nonneg (by linarith : 1≤b)
      gcongr
      exact le_max_right _ _

/-- Principal term and Euler product for a finite set of sieving primes. -/
def principalDensity (P : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ P.divisors, w d/(d.totient:ℝ)

def progressionProduct (P : ℕ) : ℝ :=
  ∏ p ∈ P.primeFactors, (1-((p.totient:ℝ))⁻¹)

private theorem principal_density_eq {P : ℕ} (hP : Squarefree P) (ho : P.Coprime 2) (w : ℕ → ℝ) :
    principalDensity P w = (progressionSieve P hP ho).mainSum w := by
  simp only [principalDensity,div_eq_mul_inv]
  rfl

/-- Uniform finite principal-coefficient estimates for the lower prime term, the
medium-prime upper terms and the switched upper sieve. The product may omit
any collection of odd primes, as required after pre-sieving. -/
theorem rosser_principal_coefficients (s₀ : ℝ) (hs₀ : 2 ≤ s₀) (hs₅ : s₀ ≤ 5) (ε : ℝ) (hε : 0<ε) :
    ∃ T : ℕ, ∀ D : ℕ, T≤D → ∀ P : ℕ, Squarefree P → P.Coprime 2 →
      (let z := ⌈(D:ℝ)^(1/s₀)⌉₊
       2≤z → (∀ p ∈ P.primeFactors, p<z) →
       progressionProduct P*(suzukiContinuousLowerFactor s₀-ε) ≤ principalDensity P (lowerRosserWeight P D)) ∧
      (∀ s : ℝ, 3/2 ≤ s → s≤4 →
       let z := ⌈(D:ℝ)^(1/s)⌉₊
       2≤z → (∀ p ∈ P.primeFactors, p<z) →
       principalDensity P (upperRosserWeight P D) ≤ progressionProduct P*(suzukiContinuousUpperFactor s+ε)) := by
  obtain ⟨K,hK,hlocal⟩ := progression_dimension
  have hsrc : SuzukiClaim145SourceParameters (16:ℝ) (1/2:ℝ) (7:ℝ) := by constructor <;> norm_num
  obtain ⟨c,_,hl⟩ := exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
    jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_,_,C,_,_,hC,hl⟩ := hl c le_rfl
  obtain ⟨c',_,hu⟩ := exists_upperRosserDensity_at_natCeil_of_suzuki_allDepth
    jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_,_,B,_,_,hB,hu⟩ := hu c' le_rfl
  obtain ⟨Dσ,_,hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16:ℝ) 5 (by norm_num)
  obtain ⟨DL,hEL⟩ := Filter.eventually_atTop.mp (eventually_all_depth_suzuki_error_half
    (H:=jr1965Section13HatLayers) (C:=C) (K:=K) (s:=s₀) jr1965Section13HatSourceContract.toSection13HatContract
    (by linarith) (by linarith) ε hε)
  obtain ⟨DU,hEU⟩ := Filter.eventually_atTop.mp (eventually_all_odd_depth_suzuki_error_upper_window
    jr1965Section13HatLayers jr1965Section13HatSourceContract.toSection13HatContract
    (C:=B) (K:=K) (d:=16) (Δ:=1/2) (by linarith) (by norm_num) (by norm_num) hε)
  refine ⟨max 2 (max ⌈Dσ⌉₊ (max ⌈DL⌉₊ ⌈DU⌉₊)),?_⟩
  intro D hD P hP ho
  let S := progressionSieve P hP ho
  have hD2 : 2≤D := by omega
  have hDσ : Dσ≤(D:ℝ) := Nat.ceil_le.mp (by omega)
  have hDL : DL≤(D:ℝ) := Nat.ceil_le.mp (by omega)
  have hDU : DU≤(D:ℝ) := Nat.ceil_le.mp (by omega)
  have hprod : AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S = progressionProduct P := rfl
  have hdims := hlocal P hP ho
  constructor
  · intro z hz hcut
    have hh := hl S K hK hdims D hD2 s₀ hs₀ (hs₅.trans (hσ _ hDσ)) hz
    let depth := 2*((suzukiSupportedBelow S z).card+1)
    have he := (hEL (D:ℝ) hDL depth).2
    have hv := suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S (z:=(z:ℝ))
      (fun p hp => by exact_mod_cast hcut p hp)
    rw [principal_density_eq hP ho,←hprod,←hv]
    change _ ≤ S.mainSum (lowerRosserWeight S.prodPrimes D)
    rw [mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt S D (z:=z) hcut]
    apply le_trans _ hh
    apply mul_le_mul_of_nonneg_left _ (suzukiVProduct_pos S _).le
    exact sub_le_sub_left he.le _
  · intro s hs hshi z hz hcut
    have hh := hu S K hK hdims D hD2 s hs hshi (hshi.trans ((by norm_num : (4:ℝ)≤5).trans (hσ _ hDσ))) hz hcut
    have he := (hEU (D:ℝ) hDU _ (show Odd (2*S.prodPrimes.primeFactors.card+1) from ⟨_,rfl⟩) s hs hshi).2
    have hv := suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S (z:=(z:ℝ))
      (fun p hp => by exact_mod_cast hcut p hp)
    rw [principal_density_eq hP ho,←hprod]
    apply hh.trans
    exact mul_le_mul_of_nonneg_left (add_le_add_right he.le _) (hv ▸ (suzukiVProduct_pos S _).le)


private theorem square_loss_at_model_scale (k : ℕ) (c : ℝ) (hc : 0<c) :
    ∀ᶠ N : ℕ in atTop, let M := ((N+2:ℕ):ℝ)
      2*M^(9/10:ℝ)*(Real.log M)^k ≤ c*N/(Real.log M)^4 := by
  have ht : Tendsto (fun N : ℕ => ((N+2:ℕ):ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 2)
  have hlo := (isLittleO_log_rpow_rpow_atTop (((k+4:ℕ):ℝ)) (by norm_num : (0:ℝ)<1/10)).bound
    (show 0<c/4 by positivity)
  filter_upwards [ht.eventually hlo,Filter.eventually_ge_atTop (2:ℕ)] with N h hN
  let M := ((N+2:ℕ):ℝ)
  have hM : 1<M := by dsimp [M]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hM0 := zero_lt_one.trans hM
  have hlog := Real.log_pos hM
  have hsmall : (Real.log M)^(k+4) ≤ c/4*M^(1/10:ℝ) := by
    simpa only [M,Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg
      (pow_nonneg hlog.le (k+4)),abs_of_nonneg (Real.rpow_nonneg hM0.le (1/10:ℝ))] using h
  have hsize : M≤2*(N:ℝ) := by dsimp [M]; push_cast; linarith [show (2:ℝ)≤N by exact_mod_cast hN]
  apply (le_div_iff₀ (pow_pos hlog 4)).mpr
  calc _ = 2*M^(9/10:ℝ)*(Real.log M)^(k+4) := by rw [pow_add]; ring
       _ ≤ 2*M^(9/10:ℝ)*(c/4*M^(1/10:ℝ)) := mul_le_mul_of_nonneg_left hsmall (by positivity)
       _ = c/2*M := by rw [show 2*M^(9/10:ℝ)*(c/4*M^(1/10:ℝ))=c/2*(M^(9/10:ℝ)*M^(1/10:ℝ)) by ring,
         ←Real.rpow_add hM0]; norm_num
       _ ≤ _ := (mul_le_mul_of_nonneg_left hsize (by positivity : 0≤c/2)).trans_eq (by ring)

private theorem scaled_cube_convolution (A : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    convolution (restrictCubes 7 (fun k => A*w k)) (restrictCubes 13 (fun k => A*w k)) n =
      A^2*convolution (restrictCubes 7 w) (restrictCubes 13 w) n := by
  unfold convolution
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  by_cases hl : Cube 7 p.1 <;> by_cases hr : Cube 13 p.2 <;> simp [restrictCubes,hl,hr]; ring

private theorem standard_rosser_cutoffs :
    ∀ᶠ N : ℕ in atTop, let M := N+2
      let z := FareyBrun.cut M 10
      let y := ⌊(M:ℝ)^(8/25:ℝ)⌋₊
      let W := FareyBrun.cut M 6
      let D := FareyBrun.cut M 2
      z<D ∧ (z+1)*y≤D ∧ W<D ∧ W≤N/2 := by
  have ht : Tendsto (fun N : ℕ => ((N+2:ℕ):ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 2)
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/300)).comp ht).eventually_ge_atTop 4] with N hx
  let M := N+2
  let x := (M:ℝ)^(1/300:ℝ)
  have hx4 : 4≤x := hx
  have hx1 : 1≤x := by linarith
  have hx0 := zero_lt_one.trans_le hx1
  have hM : 0<(M:ℝ) := by dsimp only [M]; positivity
  have hpow (n : ℕ) : x^n=(M:ℝ)^((1/300:ℝ)*n) := by
    dsimp only [x]
    exact (Real.rpow_mul_natCast hM.le _ _).symm
  have hz : FareyBrun.cut M 10=⌊x^30⌋₊ := by rw [hpow]; norm_num [FareyBrun.cut]
  have hy : ⌊(M:ℝ)^(8/25:ℝ)⌋₊=⌊x^96⌋₊ := by rw [hpow]; norm_num
  have hW : FareyBrun.cut M 6=⌊x^50⌋₊ := by rw [hpow]; norm_num [FareyBrun.cut]
  have hD : FareyBrun.cut M 2=⌊x^150⌋₊ := by rw [hpow]; norm_num [FareyBrun.cut]
  have ht' : x^300=(M:ℝ) := by rw [hpow]; norm_num
  have hgap {i j : ℕ} (h : i<j) : 2*x^i≤x^j := calc
    _ ≤ x*x^i := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hx0.le _)
    _ = x^(i+1) := by ring
    _ ≤ _ := pow_le_pow_right₀ hx1 h
  have hfloor (i : ℕ) : (⌊x^i⌋₊:ℝ)≤x^i := Nat.floor_le (pow_nonneg hx0.le i)
  have hsucc (i : ℕ) : (((⌊x^i⌋₊+1:ℕ):ℝ))≤2*x^i := by
    push_cast
    linarith only [hfloor i,one_le_pow₀ hx1 (n:=i)]
  dsimp only
  change FareyBrun.cut M 10 < FareyBrun.cut M 2 ∧ _ ∧ _ ∧ _
  rw [hz,hy,hW,hD]
  refine ⟨Nat.le_floor ((hsucc 30).trans (hgap (by decide : 30<150))),?_,
    Nat.le_floor ((hsucc 50).trans (hgap (by decide : 50<150))),?_⟩
  · apply Nat.le_floor
    rw [Nat.cast_mul]
    calc _ ≤ (2*x^30)*x^96 := mul_le_mul (hsucc 30) (hfloor 96) (Nat.cast_nonneg _) (by positivity)
         _ = 2*x^126 := by ring
         _ ≤ _ := hgap (by decide)
  · apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    have hsize : 2*x^50+2≤x^300 := calc
      _ ≤ 4*x^50 := by linarith only [one_le_pow₀ hx1 (n:=50)]
      _ ≤ 2*x^51 := by linarith only [hgap (by decide : 50<51)]
      _ ≤ _ := hgap (by decide)
    rw [ht'] at hsize
    have hn : (M:ℝ)=N+2 := by dsimp only [M]; push_cast; rfl
    rw [hn] at hsize
    exact_mod_cast (by linarith only [hsize,hfloor 50] : (⌊x^50⌋₊:ℝ)*2≤N)

open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley in
/-- At the density of the unweighted Chen indicator the model convolution
dominates the repeated-prime loss, uniformly for tests of any fixed power
of logarithmic height and both cubic residue restrictions. -/
theorem raw_model_square_margin (ρ : ℝ) (hρ : 0<ρ) (k : ℕ) :
    ∃ U₀ : ℕ, 0<U₀ ∧ ∃ c : ℝ, 0<c ∧ ∀ U : ℕ, U₀≤U → ∀ᶠ N : ℕ in atTop,
      let M := N+2
      let z := FareyBrun.cut M 10
      let y := ⌊(M:ℝ)^(8/25:ℝ)⌋₊
      let ℓ := Real.log (M:ℝ)
      let W := FareyBrun.cut M 6
      let D := FareyBrun.cut M 2
      let m := fun v => (ρ/ℓ^2)*RoughModel.modelWeight N (FareyBrun.cut N U) v
      ∀ n : ℕ, 5*N≤4*n → 4*n≤7*N → Nat.mod n 6=4 → Compatible n →
        4*(c*N/ℓ^4) ≤ convolution (restrictCubes 7 m) (restrictCubes 13 m) n ∧
        ∀ d : ℕ, ∀ h : ℕ → ℝ,
          (∀ v, 0≤h v ∧ h v≤ℓ^k) →
          convolution (restrictCubes d (rosserChenWeight N z y W D)) h n ≤
            convolution (restrictCubes d (chenWeight N)) h n + c*N/ℓ^4 := by
  obtain ⟨U₀,hU₀,B,hB,hb⟩ := RoughModel.model_convolution_lower
  let c := B*ρ^2/4
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨U₀,hU₀,c,hc,?_⟩
  intro U hU
  have hcutt := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  filter_upwards [hb U hU,switched_convolution_power,square_loss_at_model_scale k c hc,
    (tendsto_add_atTop_nat 2).eventually hcutt,standard_rosser_cutoffs] with N hm hsw hloss hfloor hlevels
  let M := N+2
  let z := FareyBrun.cut M 10
  let y := ⌊(M:ℝ)^(8/25:ℝ)⌋₊
  let ℓ := Real.log (M:ℝ)
  have hlog : 0<ℓ := Real.log_pos (by exact_mod_cast (show 1<M by dsimp [M]; omega))
  have hz : 0<z := by
    have h' : 2≤z := Nat.le_floor hfloor
    omega
  dsimp only at hm hsw hloss ⊢
  intro n h₁ h₂ h₆ hcomp
  obtain ⟨hmodel,_⟩ := hm n h₁ h₂ h₆ hcomp
  constructor
  · rw [scaled_cube_convolution]
    calc _ = (ρ/ℓ^2)^2*(B*N) := by dsimp only [c]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hmodel (sq_nonneg _)
  · let W := FareyBrun.cut M 6
    let D := FareyBrun.cut M 2
    obtain ⟨hD,hlevel,hW,hwin⟩ := hlevels
    intro d h hh
    have hcompare := rosser_switched_convolution (N:=N) (z:=z) (y:=y) (W:=W) (D:=D) hz hD hlevel hW hwin
      d n h (fun v => (hh v).1)
    exact (hcompare.trans (hsw d n h (ℓ^k) hh)).trans (add_le_add_right hloss _)

end ChenSieve

namespace PrimeFourier

open Finset OAI.Problem337.VaughanBilinear

def logPrime (k : ℕ) : ℂ := if k.Prime then (Real.log (k:ℝ) : ℂ) else 0

def exponentialSum (N : ℕ) (f : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (N+1), f k * phase ((k:ℝ)*t)

def minorFrequency (N : ℕ) (x : ℝ) : Prop :=
  let Q := ⌊(N:ℝ)^(1/3:ℝ)⌋₊
  let H : ℕ := 256*Q*(Nat.log 2 (N+2))^2
  ¬ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
     |Int.fract x - (a:ℝ)/q| ≤ (H:ℝ)/((q:ℝ)*N)

private theorem periodic_prime_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → ∀ x : ℝ, minorFrequency N x →
      ‖exponentialSum N logPrime x‖ ≤ (N:ℝ)^(5/6+ε) := by
  obtain ⟨T,hT⟩ := Conjectures.Goldbach.UnconditionalMinorFiveSixths ε hε
  refine ⟨T,?_⟩
  intro N hN x hx
  have h := hT N hN (Int.fract x) ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩ hx
  apply le_trans (le_of_eq (congrArg norm ?_)) h
  apply sum_congr rfl
  intro k _
  have he : phase ((k:ℝ)*x) = phase ((k:ℝ)*Int.fract x) := by
    rw [mul_comm (k:ℝ),mul_comm (k:ℝ),phase_nat_mul,phase_nat_mul,phase_fract]
  rw [he]
  by_cases hp : k.Prime <;> simp [logPrime,hp,phase,Real.fourierChar_apply]

private theorem character_phase {d : ℕ} [NeZero d] (k : ℕ) (j : ZMod d) :
    ZMod.stdAddChar ((k:ZMod d)*j) = phase ((k:ℝ)*j.val/d) := by
  have he : (k:ZMod d)*j = ((k*j.val:ℕ):ℤ) := by simp
  rw [he,ZMod.stdAddChar_coe,phase_eq_geometric_phase]
  congr 1
  push_cast
  ring

private theorem residue_sum (s N d : ℕ) [NeZero d] (f : ℕ → ℂ) (t : ℝ) :
    (∑ k ∈ range (N+1), if d ∣ k+s then f k*phase ((k:ℝ)*t) else 0) =
    (d:ℂ)⁻¹ * ∑ j : ZMod d, phase ((s:ℝ)*j.val/d) * exponentialSum N f (t+j.val/d) := by
  have orth (k : ℕ) : (∑ j : ZMod d, ZMod.stdAddChar ((k:ZMod d)*j)) =
      if d ∣ k then (d:ℂ) else 0 := by
    by_cases hd : d ∣ k
    · simp [(ZMod.natCast_eq_zero_iff k d).mpr hd,hd,ZMod.card]
    · rw [ite_eq_right hd]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d
        ((not_congr (ZMod.natCast_eq_zero_iff k d)).mpr hd))
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  calc
    _ = ∑ k ∈ range (N+1), (d:ℂ)⁻¹ * (∑ j : ZMod d, ZMod.stdAddChar (((k+s:ℕ):ZMod d)*j)) *
          (f k*phase ((k:ℝ)*t)) := by
      apply sum_congr rfl
      intro k _
      rw [orth]
      split_ifs <;> simp [hn]
    _ = _ := by
      simp only [exponentialSum,mul_sum,sum_mul,character_phase]
      simp only [Nat.cast_add]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      have he : phase (((k:ℝ)+s)*j.val/d) * phase ((k:ℝ)*t) =
          phase ((s:ℝ)*j.val/d)*phase ((k:ℝ)*(t+j.val/d)) := by
        simp only [phase,← Circle.coe_mul,← AddChar.map_add_eq_mul]
        congr 2
        ring
      linear_combination (d:ℂ)⁻¹ * f k * he

private theorem residue_bound (s : ℕ) {N d : ℕ} [NeZero d] {t B : ℝ} (f : ℕ → ℂ)
    (hB : ∀ j : ZMod d, ‖exponentialSum N f (t+j.val/d)‖ ≤ B) :
    ‖∑ k ∈ range (N+1), if d ∣ k+s then f k*phase ((k:ℝ)*t) else 0‖ ≤ B := by
  rw [residue_sum,norm_mul,norm_inv,Complex.norm_natCast]
  have hsum : ‖∑ j : ZMod d, phase ((s:ℝ)*j.val/d)*exponentialSum N f (t+j.val/d)‖ ≤ (d:ℝ)*B := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _j : ZMod d, B := sum_le_sum fun j _ => by simpa [norm_mul] using hB j
      _ = _ := by simp [ZMod.card]
  have hpos : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq (by field_simp)

def divisorWeight (S : Finset ℕ) (w : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ d ∈ S, if d ∣ k then w d else 0

/-- Fourier cancellation for genuine logarithmically weighted primes with shifted
divisor weights, away from the rational translates of the major arcs. -/
theorem shifted_prime_minor_arcs :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → ∀ S : Finset ℕ, 0 ∉ S →
      (S.card:ℝ) ≤ (N:ℝ)^(1/24:ℝ) → ∀ w : ℕ → ℂ, (∀ d ∈ S, ‖w d‖ ≤ 1) →
      ∀ t : ℝ, (∀ d ∈ S, ∀ j : ZMod d, minorFrequency N (t+j.val/d)) →
      ‖exponentialSum N (fun k => logPrime k * divisorWeight S w (k+2)) t‖ ≤ (N:ℝ)^(11/12:ℝ) := by
  obtain ⟨T,hT⟩ := periodic_prime_bound (by norm_num : (0:ℝ)<1/24)
  refine ⟨max 1 T,?_⟩
  intro N hN S hs hlen w hw t ht
  let F := fun d : ℕ => ∑ k ∈ range (N+1), if d ∣ k+2 then logPrime k * phase ((k:ℝ)*t) else 0
  have heq : exponentialSum N (fun k => logPrime k * divisorWeight S w (k+2)) t =
      ∑ d ∈ S, w d * F d := by
    simp only [exponentialSum,divisorWeight,F,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro k _
    split_ifs <;> ring
  rw [heq]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _d ∈ S, (N:ℝ)^(5/6+1/24:ℝ) := by
      apply sum_le_sum
      intro d hd
      let : NeZero d := ⟨fun h => hs (h ▸ hd)⟩
      have hf : ‖F d‖ ≤ (N:ℝ)^(5/6+1/24:ℝ) := residue_bound 2 logPrime
        (fun j => hT N (by omega) _ (ht d hd j))
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul (hw d hd) hf (norm_nonneg _) zero_le_one
    _ = (S.card:ℝ)*(N:ℝ)^(5/6+1/24:ℝ) := by simp
    _ ≤ (N:ℝ)^(1/24:ℝ)*(N:ℝ)^(5/6+1/24:ℝ) :=
      mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < N) : (0:ℝ)<N)]
      norm_num

private def transform {m : ℕ} [NeZero m] (h : ZMod m → ℂ) (b : ZMod m) : ℂ :=
  ∑ k : ZMod m, h k * ZMod.stdAddChar (b*k)

/-- The indicated frequencies in the finite Fourier expansion of the convolution. -/
def band {m : ℕ} [NeZero m] (A : Finset (ZMod m)) (F h : ZMod m → ℂ) (a : ZMod m) : ℂ :=
  (m:ℂ)⁻¹ * transform (fun b => if b ∈ A then F b * transform h b else 0) (-a)

private theorem inversion {m : ℕ} [NeZero m] (h : ZMod m → ℂ) (a : ZMod m) :
    (m:ℂ)⁻¹ * transform (transform h) (-a) = h a := by
  have orth (u : ZMod m) : ∑ b : ZMod m, ZMod.stdAddChar (u*b) = if u=0 then (m:ℂ) else 0 := by
    split_ifs with hu
    · simp [hu,ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hu)
  have he : transform (transform h) (-a) = ∑ k : ZMod m, h k * ∑ b : ZMod m,
      ZMod.stdAddChar ((k-a)*b) := by
    simp only [transform,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro b _
    rw [mul_assoc,← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [he]
  simp only [orth,sub_eq_zero,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  have h₀ : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp

theorem band_partition {m : ℕ} [NeZero m] (N : ℕ) (f : ℕ → ℂ) (h : ZMod m → ℂ)
    (A : Finset (ZMod m)) (a : ZMod m) :
    let F := fun b : ZMod m => exponentialSum N f (b.val/m)
    band A F h a + band Aᶜ F h a = ∑ k ∈ range (N+1), f k * h (a-k) := by
  dsimp only
  let χ : AddChar (ZMod m) ℂ := ZMod.stdAddChar
  have he (k : ℕ) (b : ZMod m) : phase ((k:ℝ)*(b.val/m)) * χ ((-a)*b) = χ ((-(a-k))*b) := by
    rw [← mul_div_assoc,← character_phase,← AddChar.map_add_eq_mul]
    congr 1
    ring
  calc
    _ = (m:ℂ)⁻¹ * ∑ b : ZMod m, exponentialSum N f (b.val/m) * transform h b * χ ((-a)*b) := by
      unfold band
      rw [← mul_add]
      congr 1
      change (∑ b : ZMod m, _) + (∑ b : ZMod m, _) = _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro b _
      by_cases hb : b ∈ A <;> simp [hb,χ]
    _ = ∑ k ∈ range (N+1), f k * ((m:ℂ)⁻¹ * transform (transform h) (-(a-k))) := by
      change (m:ℂ)⁻¹ * (∑ b : ZMod m, exponentialSum N f (b.val/m) * transform h b * χ ((-a)*b)) =
        ∑ k ∈ range (N+1), f k * ((m:ℂ)⁻¹ * (∑ b : ZMod m, transform h b * χ ((-(a-k))*b)))
      simp only [exponentialSum,sum_mul,mul_sum]
      conv_lhs => rw [sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro b _
      linear_combination (m:ℂ)⁻¹ * f k * transform h b * (he k b)
    _ = _ := by simp only [inversion]

theorem band_energy {m : ℕ} [NeZero m] (A : Finset (ZMod m)) (F h : ZMod m → ℂ)
    {B : ℝ} (hF : ∀ b ∈ A, ‖F b‖ ≤ B) :
    ∑ a : ZMod m, ‖band A F h a‖^2 ≤ B^2 * ∑ k : ZMod m, ‖h k‖^2 := by
  let g := fun b : ZMod m => if b ∈ A then F b * transform h b else 0
  have parse (v : ZMod m → ℂ) : ∑ a : ZMod m, ‖transform v a‖^2 =
      (m:ℝ)*∑ k : ZMod m, ‖v k‖^2 := B13BoundedStepProductSavingProof.cyclic_weighted_parseval v
  have hneg : ∑ a : ZMod m, ‖transform g (-a)‖^2 = ∑ a : ZMod m, ‖transform g a‖^2 :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  have hh : (∑ b : ZMod m, ‖g b‖^2) ≤ B^2 * ∑ b : ZMod m, ‖transform h b‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro b _
    by_cases hb : b ∈ A
    · simpa only [g,ite_eq_left hb,norm_mul,mul_pow] using
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF b hb) 2) (sq_nonneg ‖transform h b‖)
    · simp only [g,ite_eq_right hb,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
      positivity
  rw [parse h] at hh
  have hpos : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  change (∑ a : ZMod m, ‖(m:ℂ)⁻¹ * transform g (-a)‖^2) ≤ _
  simp only [norm_mul,norm_inv,Complex.norm_natCast,mul_pow,← mul_sum,hneg,parse g]
  calc
    _ = (m:ℝ)⁻¹ * ∑ k : ZMod m, ‖g k‖^2 := by field_simp
    _ ≤ (m:ℝ)⁻¹ * (B^2 * ((m:ℝ)*∑ k : ZMod m, ‖h k‖^2)) :=
      mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hpos.le)
    _ = _ := by field_simp

def minorBand (m N : ℕ) [NeZero m] (S : Finset ℕ) : Finset (ZMod m) :=
  univ.filter fun b => ∀ d ∈ S, ∀ j : ZMod d, minorFrequency N ((b.val:ℝ)/m+j.val/d)

/-- On the minor frequencies the exceptional targets of the actual shifted-prime
convolution have a power saving for every test of bounded quadratic mass. -/
theorem minor_convolution_exceptions :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → ∀ S : Finset ℕ, 0 ∉ S → (S.card:ℝ) ≤ (N:ℝ)^(1/24:ℝ) →
      ∀ w : ℕ → ℂ, (∀ d ∈ S, ‖w d‖ ≤ 1) → ∀ (m : ℕ) [NeZero m],
      ∀ h : ZMod m → ℂ, (∑ k : ZMod m, ‖h k‖^2) ≤ N → ∀ η : ℝ, 0 < η →
      let F := fun b : ZMod m => exponentialSum N (fun k => logPrime k * divisorWeight S w (k+2)) (b.val/m)
      (((univ : Finset (ZMod m)).filter fun a => η*N < ‖band (minorBand m N S) F h a‖).card:ℝ) ≤
        (N:ℝ)^(5/6:ℝ)/η^2 := by
  obtain ⟨T,hT⟩ := shifted_prime_minor_arcs
  refine ⟨max 1 T,?_⟩
  intro N hN S hs hlen w hw m _ h hh η hη
  dsimp only
  let F := fun b : ZMod m => exponentialSum N (fun k => logPrime k * divisorWeight S w (k+2)) (b.val/m)
  let A := minorBand m N S
  let E := (univ : Finset (ZMod m)).filter fun a => η*N < ‖band A F h a‖
  have hpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0<N)
  have hmass := (band_energy A F h (fun b hb => hT N (by omega) S hs hlen w hw _
    (mem_filter.mp hb).2)).trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  have hbad : (E.card:ℝ)*(η*N)^2 ≤ ∑ a : ZMod m, ‖band A F h a‖^2 := by
    calc
      _ = ∑ _a ∈ E, (η*N)^2 := by simp
      _ ≤ ∑ a ∈ E, ‖band A F h a‖^2 := sum_le_sum (fun a ha => pow_le_pow_left₀
        (mul_nonneg hη.le hpos.le) (mem_filter.mp ha).2.le 2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => sq_nonneg _)
  have hpow : ((N:ℝ)^(11/12:ℝ))^2*N = (N:ℝ)^(5/6:ℝ)*(N:ℝ)^2 := by
    rw [← Real.rpow_mul_natCast hpos.le,← Real.rpow_add_one hpos.ne',
      ← Real.rpow_add_natCast hpos.ne']
    norm_num
  rw [hpow] at hmass
  change (E.card:ℝ) ≤ _
  apply (le_div_iff₀ (pow_pos hη 2)).mpr
  by_contra! hlarge
  have hlt := mul_lt_mul_of_pos_right hlarge (pow_pos hpos 2)
  nlinarith only [hbad.trans hmass,hlt]

end PrimeFourier

open scoped BigOperators ComplexConjugate
namespace SwitchedArcs
open Finset OAI.Problem337

def largerFactor (n : ℕ) : ℕ := n / n.minFac

def primePair (lo hi y n : ℕ) : Prop :=
  n.minFac.Prime ∧ (largerFactor n).Prime ∧ lo < n.minFac ∧ n.minFac ≤ hi ∧
    n.minFac ≤ largerFactor n ∧ y < largerFactor n

private theorem recover_pair (n : ℕ) : n.minFac * largerFactor n = n :=
  Nat.mul_div_cancel' (Nat.minFac_dvd n)

private theorem pair_min {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≤ b) :
    (a*b).minFac = a := by
  have hprod : 1 < a*b := by nlinarith [ha.two_le,hb.two_le]
  have h := Nat.minFac_prime (by omega : a*b ≠ 1)
  have hle := Nat.minFac_le_of_dvd ha.two_le (dvd_mul_right a b)
  rcases h.dvd_mul.mp (Nat.minFac_dvd _) with h₁ | h₂
  · exact (Nat.prime_dvd_prime_iff_eq h ha).mp h₁
  · have he := (Nat.prime_dvd_prime_iff_eq h hb).mp h₂
    omega

private theorem triple_min {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≤ b) (hbc : b ≤ c) : (a*b*c).minFac = a := by
  have hprod : 1 < a*b*c := by nlinarith [ha.two_le,hb.two_le,hc.two_le,Nat.mul_le_mul ha.two_le hb.two_le]
  have h := Nat.minFac_prime (by omega : a*b*c ≠ 1)
  have hle := Nat.minFac_le_of_dvd ha.two_le ((dvd_mul_right a b).trans (dvd_mul_right (a*b) c))
  rcases h.dvd_mul.mp (Nat.minFac_dvd _) with h₁ | h₂
  · rcases h.dvd_mul.mp h₁ with hx | hx
    · exact (Nat.prime_dvd_prime_iff_eq h ha).mp hx
    · have he := (Nat.prime_dvd_prime_iff_eq h hb).mp hx
      omega
  · have he := (Nat.prime_dvd_prime_iff_eq h hc).mp h₂
    omega

def tripleRows (X lo hi y L U V W : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc L U) ×ˢ ((Icc V W).filter (primePair lo hi y))).filter fun e =>
    e.1.Prime ∧ largerFactor e.2 ≤ e.1 ∧ e.1 * e.2 ≤ X

def tripleValues (X lo hi y L U V W : ℕ) : Finset ℕ :=
  (tripleRows X lo hi y L U V W).image fun e => e.1 * e.2

theorem largest_factor_of_row {lo hi y m c : ℕ} (hm : primePair lo hi y m)
    (hc : c.Prime) (hbc : largerFactor m ≤ c) :
    largerFactor (largerFactor (c*m)) = c := by
  obtain ⟨ha,hb,_,_,hab,_⟩ := hm
  have he : c*m = m.minFac * largerFactor m * c := by rw [recover_pair,mul_comm]
  have h₁ := triple_min ha hb hc hab hbc
  have h₂ := pair_min hb hc hbc
  unfold largerFactor
  rw [he,h₁,mul_assoc,Nat.mul_div_cancel_left _ (Nat.minFac_pos _),h₂,Nat.mul_div_cancel_left _ hb.pos]

theorem tripleRows_prod_injective (X lo hi y L U V W : ℕ) :
    Set.InjOn (fun e : ℕ × ℕ => e.1*e.2) (tripleRows X lo hi y L U V W) := by
  rintro ⟨c,m⟩ hx ⟨d,n⟩ hy he
  obtain ⟨hm,hc,hbc,_⟩ := mem_filter.mp hx
  obtain ⟨hn,hd,hbd,_⟩ := mem_filter.mp hy
  have hm' := (mem_filter.mp (mem_product.mp hm).2).2
  have hn' := (mem_filter.mp (mem_product.mp hn).2).2
  change c*m=d*n at he
  have hl := congrArg (fun k => largerFactor (largerFactor k)) he
  rw [largest_factor_of_row hm' hc hbc,largest_factor_of_row hn' hd hbd] at hl
  change c=d at hl
  subst d
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hc.pos he)

/-- Every switched integer occurs once, including repeated prime factors. -/
theorem full_triple_values (X lo hi y : ℕ) :
    tripleValues X lo hi y 1 X 1 X = (Icc 1 X).filter (ChenSieve.triple lo hi y) := by
  ext k
  constructor
  · intro hk
    obtain ⟨⟨c,m⟩,he,rfl⟩ := mem_image.mp hk
    obtain ⟨h,hc,hbc,hsize⟩ := mem_filter.mp he
    obtain ⟨hl,hm⟩ := mem_product.mp h
    obtain ⟨ha,hb,hlo,hhi,hab,hy⟩ := (mem_filter.mp hm).2
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hc.pos (mem_Icc.mp (mem_filter.mp hm).1).1,hsize⟩,
      m.minFac,largerFactor m,c,ha,hb,hc,hlo,hhi,hab,hy,hbc,?_⟩
    rw [recover_pair,mul_comm]
  · intro hk
    obtain ⟨hk,a,b,c,ha,hb,hc,hlo,hhi,hab,hy,hbc,rfl⟩ := mem_filter.mp hk
    have hsize := (mem_Icc.mp hk).2
    have hm := pair_min ha hb hab
    have hb' : largerFactor (a*b) = b := by rw [largerFactor,hm,Nat.mul_div_cancel_left _ ha.pos]
    have hp := Nat.mul_pos ha.pos hb.pos
    have hcX := (Nat.le_mul_of_pos_left c hp).trans hsize
    have hmX := (Nat.le_mul_of_pos_right (a*b) hc.pos).trans hsize
    refine mem_image.mpr ⟨⟨c,a*b⟩,mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hc.pos,hcX⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hmX⟩,?_⟩⟩,hc,by simpa only [hb'] using hbc,?_⟩,?_⟩
    · simpa only [primePair,hm,hb'] using And.intro ha ⟨hb,hlo,hhi,hab,hy⟩
    · simpa only [mul_comm c] using hsize
    · exact mul_comm _ _

private def clippedColumn (θ : ℝ) (l u : ℕ → ℕ) (c n : ℕ) : ℂ :=
  if l n ≤ c ∧ c ≤ u n then HyperbolaCorrelation.phase (θ*c*n) else 0

private theorem clipped_correlation (θ : ℝ) (l u : ℕ → ℕ) (L U n k : ℕ) :
    ‖∑ c ∈ Icc L U, clippedColumn θ l u c n * conj (clippedColumn θ l u c k)‖ ≤
      VaughanBilinear.geometricBound (U+1-L) (θ*((n:ℝ)-k)) := by
  let I := max L (max (l n) (l k))
  let J := min U (min (u n) (u k))
  have hs : (Icc L U).filter (fun c => (l n ≤ c ∧ c ≤ u n) ∧ (l k ≤ c ∧ c ≤ u k)) = Icc I J := by
    ext c
    simp only [I,J,mem_filter,mem_Icc,max_le_iff,le_min_iff]
    tauto
  have he : (∑ c ∈ Icc L U, clippedColumn θ l u c n * conj (clippedColumn θ l u c k)) =
      ∑ c ∈ Icc I J, HyperbolaCorrelation.phase ((θ*((n:ℝ)-k))*c) := by
    rw [←hs,sum_filter]
    apply sum_congr rfl
    intro c _
    by_cases hn : l n ≤ c ∧ c ≤ u n <;> by_cases hk : l k ≤ c ∧ c ≤ u k <;>
      simp only [clippedColumn,hn,hk,and_self,ite_true,ite_false,false_and,and_false,
        map_zero,mul_zero,zero_mul,←HyperbolaCorrelation.phase_sub]
    congr 1
    ring
  rw [he]
  apply (HyperbolaCorrelation.phase_sum_Icc_le _ I J).trans
  apply HyperbolaCorrelation.geometricBound_mono
  dsimp [I,J]
  omega

private theorem clipped_minor_energy (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q:ℤ)) (happrox : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2)
    (l u : ℕ → ℕ) (L U V K : ℕ) (s : Finset ℕ) (hs : s ⊆ Ico V (V+K))
    (f g : ℕ → ℂ) :
    ‖∑ c ∈ Icc L U, f c * ∑ n ∈ s, g n * clippedColumn θ l u c n‖^2 ≤
      (∑ c ∈ Icc L U, ‖f c‖^2) *
      ((2*(K:ℝ)/q+1)*(2*((U+1-L:ℕ):ℝ)+4*(q:ℝ)*(1+Real.log (2*(q:ℝ))))) *
      ∑ n ∈ s, ‖g n‖^2 := by
  apply VaughanBilinear.norm_bilinear_sq_le_energy
  intro n _
  apply (sum_le_sum (fun k _ => clipped_correlation θ l u L U n k)).trans
  simpa only [Int.cast_sub,Int.cast_natCast] using
    VaughanBilinear.sum_geometricBound_difference_le θ a q hq hcop happrox (U+1-L) s
      (fun k : ℕ => (k:ℤ)) V K (fun k hk => by
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp (hs hk)
        exact mem_Ico.mpr ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩)
      (fun i _ j _ he => by change (i:ℤ)=(j:ℤ) at he; exact_mod_cast he) (n:ℤ)

/-- Fourier energy of the actual ordered triple products in a block. -/
theorem triple_minor_energy (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q:ℤ)) (happrox : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2)
    (X lo hi y L U V W : ℕ) :
    let M := ((U+1-L:ℕ):ℝ)
    let K := ((W+1-V:ℕ):ℝ)
    ‖∑ k ∈ tripleValues X lo hi y L U V W, HyperbolaCorrelation.phase (θ*k)‖^2 ≤
      M * ((2*K/q+1)*(2*M+4*(q:ℝ)*(1+Real.log (2*(q:ℝ))))) * K := by
  dsimp only
  let s := (Icc V W).filter (primePair lo hi y)
  let f := fun c : ℕ => if c.Prime then (1:ℂ) else 0
  have he : (∑ k ∈ tripleValues X lo hi y L U V W, HyperbolaCorrelation.phase (θ*k)) =
      ∑ c ∈ Icc L U, f c * ∑ n ∈ s, (1:ℂ)*clippedColumn θ largerFactor (fun n => X/n) c n := by
    rw [tripleValues,sum_image (tripleRows_prod_injective ..),tripleRows,sum_filter,sum_product]
    apply sum_congr rfl
    intro c _
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    have hpair := (mem_filter.mp hn).2
    have hnpos : 0<n := by
      rcases hpair with ⟨ha,hb,_⟩
      rw [←recover_pair n]
      exact Nat.mul_pos ha.pos hb.pos
    dsimp only
    simp only [clippedColumn,←Nat.le_div_iff_mul_le hnpos]
    by_cases hc : c.Prime <;> by_cases hb : largerFactor n ≤ c ∧ c ≤ X/n <;>
      simp only [f,hc,hb,true_and,false_and,ite_true,ite_false,zero_mul,one_mul,Nat.cast_mul,mul_assoc]
  have hs : s ⊆ Ico V (V+(W+1-V)) := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact mem_Ico.mpr ⟨h₁,by omega⟩
  have hf : (∑ c ∈ Icc L U, ‖f c‖^2) ≤ ((U+1-L:ℕ):ℝ) := by
    calc
      _ ≤ ∑ _c ∈ Icc L U, (1:ℝ) := sum_le_sum (fun c _ => by by_cases hp : c.Prime <;> simp [f,hp])
      _ = _ := by simp [Nat.card_Icc]
  have hg : (∑ _n ∈ s, ‖(1:ℂ)‖^2) ≤ ((W+1-V:ℕ):ℝ) := by
    simp only [norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (card_filter_le ..).trans_eq (Nat.card_Icc V W)
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ 1+Real.log (2*(q:ℝ)) := by
    linarith [Real.log_nonneg (show (1:ℝ) ≤ 2*q by linarith)]
  rw [he]
  apply (clipped_minor_energy θ a q hq hcop happrox largerFactor (fun n => X/n) L U V _ s hs f (fun _ => 1)).trans
  gcongr

private theorem denominator_energy_cost (X q : ℕ) (M K Y : ℝ) (hM₀ : 0≤M) (hK₀ : 0≤K)
    (hq : 0<q) (hY : 0<Y) (hleft : Y≤q) (hright : (q:ℝ)≤X/Y)
    (hM : M≤X/Y) (hK : K≤X/Y) (hMK : M*K≤4*X) :
    M*((2*K/q+1)*(2*M+4*(q:ℝ)*(1+Real.log (2*(q:ℝ)))))*K ≤
      120*(X:ℝ)^2*(1+Real.log (2*(q:ℝ)))/Y := by
  let H := 1+Real.log (2*(q:ℝ))
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hH : 1 ≤ H := by
    dsimp [H]
    linarith [Real.log_nonneg (show (1:ℝ) ≤ 2*q by linarith)]
  have hB : 0 ≤ (X:ℝ)/Y := by positivity
  have hBH := le_mul_of_one_le_right hB hH
  have h₁ : M*K/q ≤ 4*((X:ℝ)/Y) := by
    rw [←mul_div_assoc]
    exact (div_le_div_of_nonneg_right hMK (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) hY hleft)
  have hsc : (2*K/q+1)*(2*M+4*(q:ℝ)*H) ≤ 30*((X:ℝ)/Y*H) := by
    calc
      _ = 4*(M*K/q)+8*(K*H)+2*M+4*((q:ℝ)*H) := by field_simp; ring
      _ ≤ _ := by
        have hk := mul_le_mul_of_nonneg_right hK (by linarith : 0 ≤ H)
        have hqb := mul_le_mul_of_nonneg_right hright (by linarith : 0 ≤ H)
        change K*H ≤ _ at hk
        change M ≤ _ at hM
        linarith
  calc
    _ = (M*K)*((2*K/q+1)*(2*M+4*(q:ℝ)*H)) := by ring
    _ ≤ (4*(X:ℝ))*(30*((X:ℝ)/Y*H)) :=
      mul_le_mul hMK hsc (by positivity) (by positivity)
    _ = _ := by dsimp [H]; ring

/-- Uniform over approximants between the two major-arc cutoffs. -/
theorem triple_minor_saving (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q:ℤ)) (happrox : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2)
    (X lo hi y L U V W : ℕ) (Y : ℝ) (hY : 0 < Y) (hleft : Y ≤ q)
    (hright : (q:ℝ) ≤ X/Y)
    (hM : ((U+1-L:ℕ):ℝ) ≤ X/Y) (hK : ((W+1-V:ℕ):ℝ) ≤ X/Y)
    (hMK : ((U+1-L:ℕ):ℝ)*((W+1-V:ℕ):ℝ) ≤ 4*X) :
    ‖∑ k ∈ tripleValues X lo hi y L U V W, HyperbolaCorrelation.phase (θ*k)‖^2 ≤
      120*(X:ℝ)^2*(1+Real.log (2*(q:ℝ)))/Y := by
  exact (triple_minor_energy θ a q hq hcop happrox X lo hi y L U V W).trans
    (denominator_energy_cost X q _ _ Y (Nat.cast_nonneg _) (Nat.cast_nonneg _) hq hY hleft hright hM hK hMK)

private def shellTop (X lo j : ℕ) := min (2^(j+1)-1) (X/(lo+1))
private def pairTop (X lo j : ℕ) := min (X/2^j) (X/(lo+1))
private def lastShell (k : ℕ) := Nat.log 2 (largerFactor (largerFactor k))

private theorem shell_filter (X lo hi y j : ℕ) :
    (tripleValues X lo hi y 1 X 1 X).filter (fun k => lastShell k = j) =
      tripleValues X lo hi y (2^j) (shellTop X lo j) 1 (pairTop X lo j) := by
  ext k
  constructor
  · intro hk
    obtain ⟨hv,hj⟩ := mem_filter.mp hk
    obtain ⟨⟨c,m⟩,hrow,rfl⟩ := mem_image.mp hv
    obtain ⟨h,hc,hbc,hsize⟩ := mem_filter.mp hrow
    obtain ⟨hcx,hm⟩ := mem_product.mp h
    obtain ⟨hmx,hp⟩ := mem_filter.mp hm
    change c*m ≤ X at hsize
    change primePair lo hi y m at hp
    change largerFactor m ≤ c at hbc
    change Nat.log 2 (largerFactor (largerFactor (c*m))) = j at hj
    rw [largest_factor_of_row hp hc hbc] at hj
    obtain ⟨hpow,hpow'⟩ := (Nat.log_eq_iff (Or.inr ⟨by decide,hc.ne_zero⟩)).mp hj
    obtain ⟨ha,hb,hlo,_,hab,_⟩ := hp
    have hmle : lo+1 ≤ m := calc
      lo+1 ≤ m.minFac := hlo
      _ ≤ m.minFac*largerFactor m := Nat.le_mul_of_pos_right _ hb.pos
      _ = m := Nat.mul_div_cancel' (Nat.minFac_dvd _)
    have hcle : lo+1 ≤ c := by omega
    have hcH := (Nat.le_div_iff_mul_le (Nat.succ_pos lo)).mpr ((Nat.mul_le_mul_left c hmle).trans hsize)
    have hmH := (Nat.le_div_iff_mul_le (Nat.succ_pos lo)).mpr
      ((Nat.mul_le_mul_left m hcle).trans ((mul_comm c m) ▸ hsize))
    have hmJ := (Nat.le_div_iff_mul_le (by positivity : 0<2^j)).mpr
      ((Nat.mul_le_mul_left m hpow).trans ((mul_comm c m) ▸ hsize))
    exact mem_image.mpr ⟨⟨c,m⟩,mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨hpow,le_min (by omega) hcH⟩,mem_filter.mpr
        ⟨mem_Icc.mpr ⟨(mem_Icc.mp hmx).1,le_min hmJ hmH⟩,(mem_filter.mp hm).2⟩⟩,hc,hbc,hsize⟩,rfl⟩
  · intro hk
    obtain ⟨⟨c,m⟩,hrow,rfl⟩ := mem_image.mp hk
    obtain ⟨h,hc,hbc,hsize⟩ := mem_filter.mp hrow
    obtain ⟨hcx,hm⟩ := mem_product.mp h
    obtain ⟨hmx,hp⟩ := mem_filter.mp hm
    obtain ⟨hcl,hcu⟩ := mem_Icc.mp hcx
    obtain ⟨hml,hmu⟩ := mem_Icc.mp hmx
    change c ≤ min (2^(j+1)-1) (X/(lo+1)) at hcu
    change m ≤ min (X/2^j) (X/(lo+1)) at hmu
    obtain ⟨hcut,hcH⟩ := le_min_iff.mp hcu
    have hcx := hcH.trans (Nat.div_le_self ..)
    have hmx := ((le_min_iff.mp hmu).2).trans (Nat.div_le_self ..)
    refine mem_filter.mpr ⟨mem_image.mpr ⟨⟨c,m⟩,mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨hc.pos,hcx⟩,mem_filter.mpr ⟨mem_Icc.mpr ⟨hml,hmx⟩,hp⟩⟩,hc,hbc,hsize⟩,rfl⟩,?_⟩
    change Nat.log 2 (largerFactor (largerFactor (c*m))) = j
    rw [largest_factor_of_row hp hc hbc]
    have hpow : 0 < 2^(j+1) := by positivity
    exact (Nat.log_eq_iff (Or.inr ⟨by decide,hc.ne_zero⟩)).mpr ⟨hcl,by change c < 2^(j+1); omega⟩

private theorem shell_dimensions (X lo j : ℕ) (Y : ℝ) (hY : 0 < Y) (hlo : Y ≤ (lo+1:ℕ)) :
    ((shellTop X lo j+1-2^j:ℕ):ℝ) ≤ X/Y ∧ ((pairTop X lo j:ℕ):ℝ) ≤ X/Y ∧
    ((shellTop X lo j+1-2^j:ℕ):ℝ)*((pairTop X lo j:ℕ):ℝ) ≤ 4*X := by
  have hH : ((X/(lo+1):ℕ):ℝ) ≤ X/Y :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_left (by positivity) hY hlo)
  have hpos : 0<2^j := by positivity
  have h₁ : shellTop X lo j ≤ X/(lo+1) := min_le_right ..
  have h₂ : shellTop X lo j ≤ 2^(j+1)-1 := min_le_left ..
  have h₃ : pairTop X lo j ≤ X/(lo+1) := min_le_right ..
  have h₄ : pairTop X lo j ≤ X/2^j := min_le_left ..
  have hs : shellTop X lo j+1-2^j ≤ 2^j := by rw [pow_succ] at h₂; omega
  have hm := Nat.mul_le_mul hs h₄
  have hm' : (shellTop X lo j+1-2^j)*pairTop X lo j ≤ X :=
    hm.trans (Nat.mul_div_le X (2^j))
  refine ⟨le_trans ?_ hH,le_trans ?_ hH,?_⟩
  · exact_mod_cast (show shellTop X lo j+1-2^j ≤ X/(lo+1) by omega)
  · exact_mod_cast h₃
  · exact_mod_cast (by omega : (shellTop X lo j+1-2^j)*pairTop X lo j ≤ 4*X)

/-- Dyadic decomposition of the complete switched weight for an arbitrary test. -/
theorem triple_shell_sum (X lo hi y : ℕ) (f : ℕ → ℂ) :
    (∑ k ∈ (Icc 1 X).filter (ChenSieve.triple lo hi y), f k) =
      ∑ i ∈ range (Nat.log 2 X+1), ∑ k ∈ tripleValues X lo hi y (2^i)
        (min (2^(i+1)-1) (X/(lo+1))) 1 (min (X/2^i) (X/(lo+1))), f k := by
  let A := tripleValues X lo hi y 1 X 1 X
  have hbin (k : ℕ) (hk : k ∈ A) : lastShell k ∈ range (Nat.log 2 X+1) := by
    obtain ⟨⟨c,m⟩,hrow,rfl⟩ := mem_image.mp hk
    obtain ⟨h,hc,hbc,_⟩ := mem_filter.mp hrow
    obtain ⟨hcx,hm⟩ := mem_product.mp h
    apply mem_range.mpr
    change Nat.log 2 (largerFactor (largerFactor (c*m))) < Nat.log 2 X+1
    rw [largest_factor_of_row (mem_filter.mp hm).2 hc hbc]
    exact Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hcx).2)
  rw [←full_triple_values,←sum_fiberwise_of_maps_to hbin f]
  apply sum_congr rfl
  intro i _
  rw [show A.filter (fun k => lastShell k=i)=_ from shell_filter X lo hi y i]
  rfl

/-- The complete switched triple, summed over all factor sizes with their original ordering. -/
theorem full_triple_minor (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q:ℤ)) (happrox : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2)
    (X lo hi y : ℕ) (Y : ℝ) (hY : 0 < Y) (hlo : Y ≤ (lo+1:ℕ))
    (hleft : Y ≤ q) (hright : (q:ℝ) ≤ X/Y) :
    ‖∑ k ∈ (Icc 1 X).filter (ChenSieve.triple lo hi y), HyperbolaCorrelation.phase (θ*k)‖^2 ≤
      ((Nat.log 2 X+1:ℕ):ℝ)^2*(120*(X:ℝ)^2*(1+Real.log (2*(q:ℝ)))/Y) := by
  let J := range (Nat.log 2 X+1)
  let F := fun j : ℕ => ∑ k ∈ tripleValues X lo hi y (2^j) (shellTop X lo j) 1 (pairTop X lo j),
    HyperbolaCorrelation.phase (θ*k)
  let B := 120*(X:ℝ)^2*(1+Real.log (2*(q:ℝ)))/Y
  have hlog : 0 ≤ 1+Real.log (2*(q:ℝ)) := by
    have h : (1:ℝ) ≤ q := by exact_mod_cast hq
    linarith [Real.log_nonneg (show (1:ℝ) ≤ 2*q by linarith)]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hblock (j : ℕ) : ‖F j‖ ≤ Real.sqrt B := by
    apply (Real.le_sqrt (norm_nonneg _) hB).mpr
    dsimp only [F]
    obtain ⟨hm,hk,hmk⟩ := shell_dimensions X lo j Y hY hlo
    simpa only [Nat.add_sub_cancel] using
      triple_minor_saving θ a q hq hcop happrox X lo hi y (2^j) (shellTop X lo j) 1 (pairTop X lo j)
        Y hY hleft hright hm (by simpa using hk) (by simpa using hmk)
  rw [triple_shell_sum]
  change ‖∑ j ∈ J, F j‖^2 ≤ _
  have hnorm : ‖∑ j ∈ J, F j‖ ≤ ((Nat.log 2 X+1:ℕ):ℝ)*Real.sqrt B := calc
    _ ≤ ∑ j ∈ J, ‖F j‖ := norm_sum_le ..
    _ ≤ ∑ _j ∈ J, Real.sqrt B := sum_le_sum (fun j _ => hblock j)
    _ = _ := by simp [J]
  simpa only [mul_pow,Real.sq_sqrt hB,B] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2

def approxMinorBand (m X : ℕ) [NeZero m] (Y : ℝ) : Finset (ZMod m) :=
  univ.filter fun b => ∃ (a : ℤ) (q : ℕ), 0 < q ∧ IsCoprime a (q:ℤ) ∧
    |(b.val:ℝ)/m-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 ∧ Y ≤ q ∧ (q:ℝ) ≤ X/Y

/-- The exceptional set for the complete triple-product convolution on the
minor bands, for every test of bounded quadratic mass. -/
theorem triple_minor_convolution (X lo hi y m : ℕ) [NeZero m] (hX : 0 < X)
    (Y : ℝ) (hY : 1 ≤ Y) (hlo : Y ≤ (lo+1:ℕ)) (h : ZMod m → ℂ)
    (hmass : (∑ k : ZMod m, ‖h k‖^2) ≤ X) (η : ℝ) (hη : 0 < η) :
    let F := fun b : ZMod m => ∑ k ∈ (Icc 1 X).filter (ChenSieve.triple lo hi y),
      HyperbolaCorrelation.phase (((b.val:ℝ)/m)*k)
    (((univ : Finset (ZMod m)).filter (fun n => η*X < ‖PrimeFourier.band (approxMinorBand m X Y) F h n‖)).card:ℝ) ≤
      ((Nat.log 2 X+1:ℕ):ℝ)^2*120*(1+Real.log (2*(X:ℝ)))*X/(Y*η^2) := by
  let F := fun b : ZMod m => ∑ k ∈ (Icc 1 X).filter (ChenSieve.triple lo hi y),
    HyperbolaCorrelation.phase (((b.val:ℝ)/m)*k)
  let A := approxMinorBand m X Y
  let E := (univ : Finset (ZMod m)).filter (fun n => η*X < ‖PrimeFourier.band A F h n‖)
  let H := ((Nat.log 2 X+1:ℕ):ℝ)^2*120*(1+Real.log (2*(X:ℝ)))/Y
  have hXr : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hY0 : 0<Y := by linarith
  have hX0 : (0:ℝ)<X := by linarith
  have hH : 0 ≤ H := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 2*X by linarith)
    dsimp [H]
    positivity
  have hF (b : ZMod m) (hb : b ∈ A) : ‖F b‖ ≤ Real.sqrt (H*(X:ℝ)^2) := by
    obtain ⟨a,q,hq,hcop,ha,hleft,hright⟩ := (mem_filter.mp hb).2
    have hqX := hright.trans (div_le_self hX0.le hY)
    have hqr : (0:ℝ)<q := by exact_mod_cast hq
    apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg hH (sq_nonneg _))).mpr
    apply (full_triple_minor _ a q hq hcop ha X lo hi y Y hY0 hlo hleft hright).trans
    calc
      _ ≤ ((Nat.log 2 X+1:ℕ):ℝ)^2*(120*(X:ℝ)^2*(1+Real.log (2*(X:ℝ)))/Y) := by gcongr
      _ = _ := by dsimp [H]; ring
  have henergy := PrimeFourier.band_energy A F h hF
  rw [Real.sq_sqrt (mul_nonneg hH (sq_nonneg _))] at henergy
  have hbound := henergy.trans (mul_le_mul_of_nonneg_left hmass (mul_nonneg hH (sq_nonneg _)))
  have hbad : (E.card:ℝ)*(η*X)^2 ≤ ∑ n : ZMod m, ‖PrimeFourier.band A F h n‖^2 := by
    calc
      _ = ∑ _n ∈ E, (η*X)^2 := by simp
      _ ≤ ∑ n ∈ E, ‖PrimeFourier.band A F h n‖^2 :=
        sum_le_sum (fun n hn => pow_le_pow_left₀ (mul_nonneg hη.le hX0.le) (mem_filter.mp hn).2.le 2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun n _ _ => sq_nonneg _)
  change (E.card:ℝ) ≤ _
  have hh : (E.card:ℝ)*η^2 ≤ H*X := by
    apply le_of_mul_le_mul_right (a:=(X:ℝ)^2) _ (by positivity)
    calc
      _ = (E.card:ℝ)*(η*X)^2 := by ring
      _ ≤ _ := hbad.trans hbound
      _ = _ := by ring
  apply (le_div_iff₀ (mul_pos hY0 (sq_pos_of_pos hη))).mpr
  calc
    _ = ((E.card:ℝ)*η^2)*Y := by ring
    _ ≤ (H*X)*Y := mul_le_mul_of_nonneg_right hh hY0.le
    _ = _ := by dsimp [H]; field_simp

/-- Outside the narrow rational neighborhoods, Dirichlet approximation supplies
a denominator in the range used by the complete triple estimate. -/
theorem mem_minor_of_outside_major {m X P : ℕ} [NeZero m] (b : ZMod m)
    (hP : 0 < P) (hPX : P ≤ X) (hout : ∀ (a : ℤ) (q : ℕ), 0 < q → q < P → IsCoprime a (q:ℤ) →
      (P:ℝ)/((q:ℝ)*X) < |(b.val:ℝ)/m-(a:ℝ)/q|) : b ∈ approxMinorBand m X P := by
  let t := (b.val:ℝ)/m
  let B := X/P
  have hB : 0<B := Nat.div_pos hPX hP
  obtain ⟨v,hv,hvB⟩ := Real.exists_rat_abs_sub_le_and_den_le t hB
  rw [Rat.cast_def] at hv
  have hd : (0:ℝ)<v.den := by exact_mod_cast v.pos
  have hpr : (0:ℝ)<P := by exact_mod_cast hP
  have hxr : (0:ℝ)<X := by exact_mod_cast hP.trans_le hPX
  have hcop : IsCoprime v.num (v.den:ℤ) := by
    exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using v.reduced)
  have hfrac : (1:ℝ)/(((B:ℝ)+1)*v.den) ≤ P/((v.den:ℝ)*X) := by
    have he : (X:ℝ) ≤ P*((B:ℝ)+1) := by
      exact_mod_cast (Nat.lt_mul_div_succ X hP).le
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left he hd.le]
  have hden : P ≤ v.den := by
    by_contra! h
    exact (not_lt_of_ge (hv.trans hfrac)) (hout v.num v.den v.pos h hcop)
  have hbr : (v.den:ℝ) ≤ (B:ℝ)+1 := by exact_mod_cast (Nat.le_succ_of_le hvB)
  apply mem_filter.mpr
  refine ⟨mem_univ _,v.num,v.den,v.pos,hcop,hv.trans ?_,by exact_mod_cast hden,?_⟩
  · apply one_div_le_one_div_of_le (by positivity)
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hbr hd.le
  · exact (by exact_mod_cast hvB : (v.den:ℝ) ≤ B).trans Nat.cast_div_le

private theorem residue_grid (M d : ℕ) (hd : 0 < d) (F : ℕ → ℂ) :
    (∑ t ∈ range (M*d), F t) = ∑ a ∈ range d, ∑ m ∈ range M, F (a+d*m) := by
  rw [←sum_product']
  symm
  apply sum_nbij' (fun e : ℕ × ℕ => e.1+d*e.2) (fun t : ℕ => (Nat.mod t d,t/d))
  · rintro ⟨a,m⟩ h
    obtain ⟨ha,hm⟩ := mem_product.mp h
    have hm' := Nat.mul_le_mul_left d (mem_range.mp hm : m+1≤M)
    rw [Nat.mul_succ,Nat.mul_comm d M] at hm'
    apply mem_range.mpr
    change a+d*m < M*d
    have := mem_range.mp ha
    omega
  · intro t ht
    apply mem_product.mpr
    exact ⟨mem_range.mpr (Nat.mod_lt _ hd),mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (mem_range.mp ht))⟩
  · rintro ⟨a,m⟩ he
    have ha := mem_range.mp (mem_product.mp he).1
    apply Prod.ext
    · exact (Nat.add_mul_mod_self_left a d m).trans (Nat.mod_eq_of_lt ha)
    · change (a+d*m)/d=m
      rw [Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt ha,zero_add]
  · intro t _
    exact Nat.mod_add_div _ _
  · intro e _
    rfl

private def allowedPairs (d r : ℕ) : Finset (ℕ × ℕ) :=
  ((range d) ×ˢ (range d)).filter (fun e => Nat.ModEq d (e.1*e.2) r)

private theorem count_allowed (d r : ℕ) (hr : r.Coprime d) : (allowedPairs d r).card ≤ d := by
  have hinj : Set.InjOn (fun e : ℕ × ℕ => e.1) (allowedPairs d r) := by
    rintro ⟨a,b⟩ hx ⟨c,e⟩ hy he
    change a=c at he
    subst c
    obtain ⟨hh,hb⟩ := mem_filter.mp hx
    obtain ⟨hh',he⟩ := mem_filter.mp hy
    have hg : (a*b).Coprime d := hb.gcd_eq.trans hr
    have heq := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_mul_iff_left.mp hg).1.symm (hb.trans he.symm)
    have hb' : b<d := mem_range.mp (mem_product.mp hh).2
    have he' : e<d := mem_range.mp (mem_product.mp hh').2
    have hres : Nat.mod b d = Nat.mod e d := heq
    have hcast : b=e := (Nat.mod_eq_of_lt hb').symm.trans (hres.trans (Nat.mod_eq_of_lt he'))
    exact Prod.ext rfl hcast
  have hsub : (allowedPairs d r).image Prod.fst ⊆ range d := image_subset_iff.mpr fun e he =>
    (mem_product.mp (mem_filter.mp he).1).1
  rw [←card_image_of_injOn hinj]
  simpa using card_le_card hsub

private def residueBox (M K d a b : ℕ) (f g : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ m ∈ range M, ∑ n ∈ range K, f (a+d*m)*g (b+d*n)*
    HyperbolaCorrelation.phase (θ*(a+d*m:ℕ)*(b+d*n:ℕ))

def congruenceBilinear (M K d r : ℕ) (f g : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ v ∈ range (M*d), ∑ t ∈ range (K*d), if Nat.ModEq d (v*t) r then
    f v*g t*HyperbolaCorrelation.phase (θ*v*t) else 0

private theorem congruence_boxes (M K d r : ℕ) (hd : 0 < d) (f g : ℕ → ℂ) (θ : ℝ) :
    congruenceBilinear M K d r f g θ = ∑ e ∈ allowedPairs d r, residueBox M K d e.1 e.2 f g θ := by
  rw [congruenceBilinear,residue_grid M d hd,allowedPairs,sum_filter,sum_product]
  apply sum_congr rfl
  intro a ha
  simp_rw [residue_grid K d hd]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  have hbnd (u v : ℕ) : Nat.ModEq d (u+d*v) u := Nat.add_mul_mod_self_left u d v
  by_cases h : Nat.ModEq d (a*b) r
  · rw [ite_eq_left h]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro n _
    have ht := ((hbnd a m).mul (hbnd b n)).trans h
    rw [ite_eq_left ht]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro m _
    apply sum_eq_zero
    intro n _
    rw [ite_eq_right (fun he => h (((hbnd a m).mul (hbnd b n)).symm.trans he))]

private theorem residue_box_energy (M K d a b : ℕ) (hM : 0 < M) (f g : ℕ → ℂ)
    (hf : ∀ k, ‖f k‖ ≤ 1) (hg : ∀ k, ‖g k‖ ≤ 1)
    (θ : ℝ) (v : ℤ) (q : ℕ) (hq : 0 < q) (hc : IsCoprime v (q:ℤ))
    (ha : |θ*(d:ℝ)^2-(v:ℝ)/q| ≤ 1/(q:ℝ)^2) :
    ‖residueBox M K d a b f g θ‖^2 ≤
      (M:ℝ)*((2*(K:ℝ)/q+1)*(2*(M:ℝ)+4*q*(1+Real.log (2*(q:ℝ)))))*K := by
  let u := fun m : ℕ => f (a+d*m)*HyperbolaCorrelation.phase (θ*(a*b:ℕ)+θ*(d*b:ℕ)*m)
  let z := fun n : ℕ => g (b+d*n)*HyperbolaCorrelation.phase (θ*(a*d:ℕ)*n)
  have hI : range M = Icc 0 (M-1) := by ext n; simp only [mem_range,mem_Icc,Nat.zero_le,true_and]; omega
  have hlen : M-1+1-0=M := by omega
  have he : residueBox M K d a b f g θ =
      ∑ m ∈ Icc 0 (M-1), u m*∑ n ∈ range K, z n*clippedColumn (θ*(d:ℝ)^2) (fun _ => 0) (fun _ => M) m n := by
    rw [residueBox,hI]
    apply sum_congr rfl
    intro m hm
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    have hcl : 0 ≤ m ∧ m ≤ M := ⟨Nat.zero_le _,(mem_Icc.mp hm).2.trans (Nat.sub_le ..)⟩
    have hcol : clippedColumn (θ*(d:ℝ)^2) (fun _ => 0) (fun _ => M) m n =
        HyperbolaCorrelation.phase (θ*(d:ℝ)^2*m*n) := ite_eq_left hcl
    rw [hcol]
    dsimp only [u,z]
    have hp : θ*((a+d*m:ℕ):ℝ)*((b+d*n:ℕ):ℝ) =
        (θ*(a*b:ℕ)+θ*(d*b:ℕ)*m) + θ*(a*d:ℕ)*n + θ*(d:ℝ)^2*m*n := by push_cast; ring
    rw [hp,HyperbolaCorrelation.phase_add,HyperbolaCorrelation.phase_add]
    ring
  have hu : (∑ m ∈ Icc 0 (M-1), ‖u m‖^2) ≤ (M:ℝ) := by
    rw [←hI]
    calc
      _ ≤ ∑ _m ∈ range M, (1:ℝ)^2 := sum_le_sum (fun m _ => pow_le_pow_left₀ (norm_nonneg _)
        (by simpa only [u,norm_mul,HyperbolaCorrelation.norm_phase,mul_one] using hf (a+d*m)) 2)
      _ = _ := by simp
  have hz : (∑ n ∈ range K, ‖z n‖^2) ≤ (K:ℝ) := calc
    _ ≤ ∑ _n ∈ range K, (1:ℝ)^2 := sum_le_sum (fun n _ => pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [z,norm_mul,HyperbolaCorrelation.norm_phase,mul_one] using hg (b+d*n)) 2)
    _ = _ := by simp
  have hsub : range K ⊆ Ico 0 (0+K) := by simp
  have hh := clipped_minor_energy (θ*(d:ℝ)^2) v q hq hc ha (fun _ => 0) (fun _ => M)
    0 (M-1) 0 K (range K) hsub u z
  rw [hlen] at hh
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ 1+Real.log (2*(q:ℝ)) := by linarith [Real.log_nonneg (show (1:ℝ) ≤ 2*q by linarith)]
  rw [he]
  apply hh.trans
  gcongr

/-- Type II with an actual product congruence, both coefficients arbitrary.
In each pair of residue classes the remaining bilinear frequency is d squared times theta. -/
theorem long_typeII_residue_energy (M K d r : ℕ) (hM : 0 < M) (hd : 0 < d) (hr : r.Coprime d)
    (f g : ℕ → ℂ) (hf : ∀ k, ‖f k‖ ≤ 1) (hg : ∀ k, ‖g k‖ ≤ 1)
    (θ : ℝ) (v : ℤ) (q : ℕ) (hq : 0 < q) (hc : IsCoprime v (q:ℤ))
    (ha : |θ*(d:ℝ)^2-(v:ℝ)/q| ≤ 1/(q:ℝ)^2) :
    ‖congruenceBilinear M K d r f g θ‖^2 ≤
      (d:ℝ)^2*((M:ℝ)*((2*(K:ℝ)/q+1)*(2*(M:ℝ)+4*q*(1+Real.log (2*(q:ℝ)))))*K) := by
  let B := (M:ℝ)*((2*(K:ℝ)/q+1)*(2*(M:ℝ)+4*q*(1+Real.log (2*(q:ℝ)))))*K
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ 1+Real.log (2*(q:ℝ)) := by linarith [Real.log_nonneg (show (1:ℝ) ≤ 2*q by linarith)]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hh (e : ℕ × ℕ) : ‖residueBox M K d e.1 e.2 f g θ‖ ≤ Real.sqrt B :=
    (Real.le_sqrt (norm_nonneg _) hB).mpr (residue_box_energy M K d e.1 e.2 hM f g hf hg θ v q hq hc ha)
  have hn : ‖congruenceBilinear M K d r f g θ‖ ≤ (d:ℝ)*Real.sqrt B := by
    rw [congruence_boxes M K d r hd]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _e ∈ allowedPairs d r, Real.sqrt B := sum_le_sum (fun e _ => hh e)
      _ = ((allowedPairs d r).card:ℝ)*Real.sqrt B := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count_allowed d r hr) (Real.sqrt_nonneg _)
  simpa only [mul_pow,Real.sq_sqrt hB,B] using pow_le_pow_left₀ (norm_nonneg _) hn 2

/-- The saving is relative to the size d M K of the permitted residue pairs. -/
theorem long_typeII_minor_saving (M K d r : ℕ) (hM : 0 < M) (hd : 0 < d) (hr : r.Coprime d)
    (f g : ℕ → ℂ) (hf : ∀ k, ‖f k‖ ≤ 1) (hg : ∀ k, ‖g k‖ ≤ 1)
    (θ : ℝ) (v : ℤ) (q : ℕ) (hq : 0 < q) (hc : IsCoprime v (q:ℤ))
    (ha : |θ*(d:ℝ)^2-(v:ℝ)/q| ≤ 1/(q:ℝ)^2) (Y : ℝ) (hY : 0 < Y)
    (hYM : Y ≤ M) (hYK : Y ≤ K) (hYq : Y ≤ q) (hqY : (q:ℝ) ≤ (M:ℝ)*K/Y) :
    ‖congruenceBilinear M K d r f g θ‖^2 ≤
      18*((d:ℝ)*M*K)^2*(1+Real.log (2*(q:ℝ)))/Y := by
  let B := (M:ℝ)*K/Y
  let H := 1+Real.log (2*(q:ℝ))
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hH : 1 ≤ H := by dsimp [H]; linarith [Real.log_nonneg (show (1:ℝ) ≤ 2*q by linarith)]
  have hM' : (M:ℝ) ≤ B := (le_div_iff₀ hY).mpr (mul_le_mul_of_nonneg_left hYK (Nat.cast_nonneg _))
  have hK' : (K:ℝ) ≤ B := by
    apply (le_div_iff₀ hY).mpr
    rw [mul_comm (M:ℝ) (K:ℝ)]
    exact mul_le_mul_of_nonneg_left hYM (Nat.cast_nonneg _)
  have h₁ : (M:ℝ)*K/q ≤ B := div_le_div_of_nonneg_left (by positivity) hY hYq
  have hBH : B ≤ B*H := le_mul_of_one_le_right (by dsimp [B]; positivity) hH
  have hkH := mul_le_mul_of_nonneg_right hK' (by linarith : 0 ≤ H)
  have hqH := mul_le_mul_of_nonneg_right hqY (by linarith : 0 ≤ H)
  change (q:ℝ)*H ≤ B*H at hqH
  have hsc : (2*(K:ℝ)/q+1)*(2*(M:ℝ)+4*q*H) ≤ 18*(B*H) := by
    calc
      _ = 4*((M:ℝ)*K/q)+8*((K:ℝ)*H)+2*M+4*((q:ℝ)*H) := by field_simp; ring
      _ ≤ _ := by linarith
  apply (long_typeII_residue_energy M K d r hM hd hr f g hf hg θ v q hq hc ha).trans
  change (d:ℝ)^2*((M:ℝ)*((2*(K:ℝ)/q+1)*(2*(M:ℝ)+4*q*H))*K) ≤ _
  calc
    _ ≤ (d:ℝ)^2*((M:ℝ)*(18*(B*H))*K) := by gcongr
    _ = _ := by dsimp [B,H]; ring

def scaledDen (q d : ℕ) : ℕ := q/(q.gcd (d^2))

/-- Only moduli sharing a large divisor of q can turn its denominator into one
below Y when the phase is multiplied by the square of the modulus. -/
theorem resonant_moduli_card {q D Y G : ℕ} (hq : 0 < q) (hG : 0 < G) (hcut : Y*G^2 ≤ q) :
    (((Icc 1 D).filter (fun d => scaledDen q d < Y)).card:ℝ) ≤
      (q.divisors.card:ℝ)*D/G := by
  let B := q.divisors.filter (fun h => G ≤ h)
  let A := fun h : ℕ => (range (D+1)).filter (fun d => d ≠ 0 ∧ h ∣ d)
  have hsub : (Icc 1 D).filter (fun d => scaledDen q d < Y) ⊆ B.biUnion A := by
    intro d hd
    obtain ⟨hd,hY⟩ := mem_filter.mp hd
    obtain ⟨hd0,hdD⟩ := mem_Icc.mp hd
    have hg := Nat.gcd_pos_of_pos_left d hq
    have hsq : q.gcd (d^2) ≤ (q.gcd d)^2 := Nat.le_of_dvd (pow_pos hg _) (by
      simpa only [pow_two] using Nat.gcd_mul_right_dvd_mul_gcd q d d)
    have he : scaledDen q d*q.gcd (d^2)=q := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
    have ht : G ≤ q.gcd d := by
      by_contra! h
      have hs' := hsq.trans (Nat.pow_le_pow_left h.le 2)
      have hlt := (Nat.mul_le_mul_left (scaledDen q d) hs').trans_lt (Nat.mul_lt_mul_of_pos_right hY (pow_pos hG 2))
      omega
    exact mem_biUnion.mpr ⟨q.gcd d,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hq.ne'⟩,ht⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hdD),Nat.one_le_iff_ne_zero.mp hd0,Nat.gcd_dvd_right ..⟩⟩
  have hh := (card_le_card hsub).trans (card_biUnion_le (s:=B) (t:=A))
  calc
    _ ≤ ∑ h ∈ B, ((A h).card:ℝ) := by exact_mod_cast hh
    _ ≤ ∑ _h ∈ B, (D:ℝ)/G := by
      apply sum_le_sum
      intro h hm
      rw [show (A h).card = D/h from Nat.card_multiples' D h]
      exact Nat.cast_div_le.trans ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hG)
        (by exact_mod_cast (mem_filter.mp hm).2)) : (D:ℝ)/h ≤ (D:ℝ)/G)
    _ = (B.card:ℝ)*((D:ℝ)/G) := by simp
    _ ≤ (q.divisors.card:ℝ)*((D:ℝ)/G) := mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le ..) (by positivity)
    _ = _ := by ring

private theorem scaled_fraction {a q d : ℕ} (hq : 0<q) (ha : a.Coprime q) :
    ∃ v : ℤ, IsCoprime v (scaledDen q d:ℤ) ∧
      (a:ℝ)/q*(d:ℝ)^2 = (v:ℝ)/(scaledDen q d) := by
  let t := q.gcd (d^2)
  have ht : 0<t := Nat.gcd_pos_of_pos_left _ hq
  have htq : t ∣ q := Nat.gcd_dvd_left ..
  have htd : t ∣ d^2 := Nat.gcd_dvd_right ..
  have hv : (a*(d^2/t)).Coprime (q/t) :=
    (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd htq) ha).mul_left (Nat.coprime_div_gcd_div_gcd ht).symm
  refine ⟨(a*(d^2/t):ℕ),hv.isCoprime,?_⟩
  change (a:ℝ)/q*(d:ℝ)^2 = ((a*(d^2/t):ℕ):ℝ)/((q/t:ℕ):ℝ)
  have ht' : (t:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Nat.cast_mul,Nat.cast_div htd ht',Nat.cast_pow,Nat.cast_div htq ht']
  field_simp

private theorem congruence_trivial (M K d r : ℕ) (hd : 0 < d) (hr : r.Coprime d)
    (f g : ℕ → ℂ) (hf : ∀ k, ‖f k‖ ≤ 1) (hg : ∀ k, ‖g k‖ ≤ 1) (θ : ℝ) :
    ‖congruenceBilinear M K d r f g θ‖ ≤ (d:ℝ)*M*K := by
  have hbox (e : ℕ × ℕ) : ‖residueBox M K d e.1 e.2 f g θ‖ ≤ (M:ℝ)*K := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _m ∈ range M, (K:ℝ) := by
        apply sum_le_sum
        intro m _
        apply (norm_sum_le ..).trans
        calc
          _ ≤ ∑ _n ∈ range K, (1:ℝ) := by
            apply sum_le_sum
            intro n _
            simp only [norm_mul,HyperbolaCorrelation.norm_phase,mul_one]
            simpa only [one_mul] using mul_le_mul (hf _) (hg _) (norm_nonneg _) zero_le_one
          _ = _ := by simp
      _ = _ := by simp
  rw [congruence_boxes M K d r hd]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _e ∈ allowedPairs d r, (M:ℝ)*K := sum_le_sum (fun e _ => hbox e)
    _ = ((allowedPairs d r).card:ℝ)*((M:ℝ)*K) := by simp
    _ ≤ (d:ℝ)*((M:ℝ)*K) := mul_le_mul_of_nonneg_right (by exact_mod_cast count_allowed d r hr) (by positivity)
    _ = _ := by ring

/-- A modulus average including the resonant divisors. The approximation is
retained for every sublattice in the indicated rational neighborhood. -/
theorem long_typeII_rational_average (D r a q Y G : ℕ) (hq : 0 < q) (ha : a.Coprime q)
    (hY : 0 < Y) (hG : 0 < G) (hcut : Y*G^2 ≤ q) (θ : ℝ)
    (hθ : |θ-(a:ℝ)/q| *(D:ℝ)^2 ≤ 1/(q:ℝ)^2)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 D) (hu : ∀ d ∈ S, r.Coprime d)
    (M K : ℕ → ℕ) (hM : ∀ d ∈ S, Y ≤ M d) (hK : ∀ d ∈ S, Y ≤ K d)
    (hmax : ∀ d ∈ S, (q:ℝ) ≤ (M d:ℝ)*K d/Y)
    (f g : ℕ → ℂ) (hf : ∀ k, ‖f k‖ ≤ 1) (hg : ∀ k, ‖g k‖ ≤ 1)
    (B : ℝ) (hB : 0 ≤ B) (hsize : ∀ d ∈ S, (d:ℝ)*M d*K d ≤ B) :
    (∑ d ∈ S, ‖congruenceBilinear (M d) (K d) d r f g θ‖) ≤
      B*((S.card:ℝ)*Real.sqrt (18*(1+Real.log (2*(q:ℝ)))/Y)+(q.divisors.card:ℝ)*D/G) := by
  let C := Real.sqrt (18*(1+Real.log (2*(q:ℝ)))/Y)
  let E := S.filter (fun d => scaledDen q d < Y)
  let A := S.filter (fun d => ¬scaledDen q d < Y)
  let F := fun d : ℕ => ‖congruenceBilinear (M d) (K d) d r f g θ‖
  have hYr : (0:ℝ)<Y := by exact_mod_cast hY
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ 1+Real.log (2*(q:ℝ)) := by linarith [Real.log_nonneg (show (1:ℝ) ≤ 2*q by linarith)]
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hgood (d : ℕ) (hd : d ∈ A) : F d ≤ B*C := by
    obtain ⟨hd,hYd⟩ := mem_filter.mp hd
    have hlow : Y ≤ scaledDen q d := by omega
    have hdq := Nat.div_le_self q (q.gcd (d^2))
    change scaledDen q d ≤ q at hdq
    have hd1 := (mem_Icc.mp (hs hd)).1
    obtain ⟨v,hv,he⟩ := scaled_fraction (d:=d) hq ha
    have hk := (mem_Icc.mp (hs hd)).2
    have hx : |θ*(d:ℝ)^2-(v:ℝ)/(scaledDen q d)| ≤ 1/(scaledDen q d:ℝ)^2 := by
      rw [←he,←sub_mul,abs_mul,abs_of_nonneg (sq_nonneg (d:ℝ))]
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) d) (by exact_mod_cast hk : (d:ℝ) ≤ D) 2) (abs_nonneg _)).trans
      apply hθ.trans
      exact one_div_le_one_div_of_le (by exact_mod_cast pow_pos (hY.trans_le hlow) 2)
        (by exact_mod_cast Nat.pow_le_pow_left hdq 2)
    have hb := long_typeII_minor_saving (M d) (K d) d r (hY.trans_le (hM d hd)) hd1 (hu d hd)
      f g hf hg θ v _ (hY.trans_le hlow) hv hx Y hYr (by exact_mod_cast hM d hd) (by exact_mod_cast hK d hd)
      (by exact_mod_cast hlow) ((by exact_mod_cast hdq : (scaledDen q d:ℝ) ≤ q).trans (hmax d hd))
    have hB' := hsize d hd
    have hdp : (0:ℝ) < scaledDen q d := by exact_mod_cast hY.trans_le hlow
    have hl : Real.log (2*(scaledDen q d:ℝ)) ≤ Real.log (2*(q:ℝ)) :=
      Real.log_le_log (mul_pos (by norm_num) hdp)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hdq) (by norm_num))
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB hC)).mp
    rw [mul_pow,show C^2 = 18*(1+Real.log (2*(q:ℝ)))/Y from Real.sq_sqrt (by positivity)]
    apply hb.trans
    calc
      _ ≤ 18*((d:ℝ)*M d*K d)^2*(1+Real.log (2*(q:ℝ)))/Y := by gcongr
      _ ≤ 18*B^2*(1+Real.log (2*(q:ℝ)))/Y := by gcongr
      _ = _ := by ring
  have hbad (d : ℕ) (hd : d ∈ E) : F d ≤ B :=
    (congruence_trivial (M d) (K d) d r (mem_Icc.mp (hs (mem_filter.mp hd).1)).1
      (hu _ (mem_filter.mp hd).1) f g hf hg θ).trans (hsize _ (mem_filter.mp hd).1)
  have hEc : (E.card:ℝ) ≤ (q.divisors.card:ℝ)*D/G := by
    apply le_trans _ (resonant_moduli_card hq hG hcut)
    exact_mod_cast card_le_card (filter_subset_filter _ hs)
  have hAc : (A.card:ℝ) ≤ S.card := by exact_mod_cast card_filter_le ..
  change (∑ d ∈ S,F d) ≤ B*((S.card:ℝ)*C+(q.divisors.card:ℝ)*D/G)
  rw [←sum_filter_add_sum_filter_not S (fun d => scaledDen q d < Y) F]
  calc
    _ ≤ (∑ _d ∈ E, B) + ∑ _d ∈ A, B*C := add_le_add (sum_le_sum hbad) (sum_le_sum hgood)
    _ = (E.card:ℝ)*B+(A.card:ℝ)*(B*C) := by simp
    _ ≤ ((q.divisors.card:ℝ)*D/G)*B+(S.card:ℝ)*(B*C) := by gcongr
    _ = _ := by ring

open RationalPhaseSpacing

private def nearIndices (θ : ℝ) (N : ℕ) (Z : ℝ) : Finset ℕ :=
  (Ioc 0 N).filter (fun n => intDistance (θ*n) ≤ 2/Z)

private theorem nearIndices_card (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hc : IsCoprime a (q:ℤ)) (ha : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2)
    (N : ℕ) (Z : ℝ) (hZ : 0 < Z) :
    ((nearIndices θ N Z).card:ℝ) ≤
      (2*(N:ℝ)/q+1)*(2+8*(q:ℝ)*(1+Real.log (2*(q:ℝ)))/Z) := by
  let A := nearIndices θ N Z
  let F := fun n : ℤ => truncatedInv (Z/2) (intDistance (θ*n))
  have hcap (n : ℕ) (hn : n ∈ A) : F n = Z/2 := by
    have hn' := (mem_filter.mp hn).2
    dsimp only [F]
    rw [Int.cast_natCast,truncatedInv]
    split_ifs with hz
    · rfl
    · apply min_eq_left
      have hp := (intDistance_nonneg (θ*n)).lt_of_ne' hz
      apply (le_div_iff₀ hp).mpr
      exact (calc
        Z/2 * intDistance (θ*n) ≤ Z/2*(2/Z) := by gcongr
        _ = 1 := by field_simp)
  have hs : A.image (fun n : ℕ => (n:ℤ)) ⊆ Ico (1:ℤ) (1+N) := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    obtain ⟨h0,hnN⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    exact mem_Ico.mpr (by omega)
  have hsum : (A.card:ℝ)*(Z/2) ≤ (2*(N:ℝ)/q+1)*(2*(Z/2)+4*(q:ℝ)*(1+Real.log (2*(q:ℝ)))) := calc
    _ = ∑ n ∈ A, F n := by rw [sum_congr rfl hcap]; simp
    _ = ∑ k ∈ A.image (fun n : ℕ => (n:ℤ)), F k := (sum_image (fun x _ y _ h => Int.ofNat_inj.mp h)).symm
    _ ≤ ∑ k ∈ Ico (1:ℤ) (1+N), F k := sum_le_sum_of_subset_of_nonneg hs
      (fun k _ _ => truncatedInv_nonneg (by positivity) (intDistance_nonneg _))
    _ ≤ _ := sum_truncatedInv_intDistance_interval_le θ a q hq hc ha 1 N (Z/2) (by positivity)
  apply le_of_mul_le_mul_right (a:=Z/2) _ (by positivity)
  exact hsum.trans_eq (by field_simp; ring)

private def quadraticHits (θ : ℝ) (Z : ℝ) (t : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun d => ∃ b : ℤ, |θ*t*(d:ℝ)^2-b| ≤ 1/Z)

private theorem ordered_pairs_card (E : Finset ℕ) :
    E.card^2 ≤ E.card + 2*(((E ×ˢ E).filter (fun p => p.2 < p.1)).card) := by
  let P := (E ×ˢ E).filter (fun p => p.2 < p.1)
  let A := E.image (fun n => (n,n))
  have hsub : E ×ˢ E ⊆ A ∪ P ∪ P.image Prod.swap := by
    rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h
    rcases lt_trichotomy u v with hl | he | hg
    · exact mem_union_right _ (mem_image.mpr ⟨(v,u),mem_filter.mpr ⟨mem_product.mpr ⟨hv,hu⟩,hl⟩,rfl⟩)
    · subst v
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨u,hu,rfl⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,hg⟩))
  have hb := (card_le_card hsub).trans (card_union_le ..)
  have hA : A.card ≤ E.card := card_image_le
  have hP : (P.image Prod.swap).card ≤ P.card := card_image_le
  have hh := card_union_le A P
  rw [card_product,←pow_two] at hb
  change E.card^2 ≤ E.card + 2*P.card
  omega

/-- Differencing the square of a modulus turns two small phases into an ordinary
near-integer frequency. Its positive divisor and its value recover the ordered pair. -/
private theorem quadratic_hits_pairs (θ : ℝ) (Z : ℝ) (D Y t : ℕ) (ht : 0 < t) (htY : t ≤ Y)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 D) :
    (quadraticHits θ Z t S).card^2 ≤ S.card +
      2*(∑ k ∈ nearIndices θ (Y*D^2) Z, k.divisors.card) := by
  let E := quadraticHits θ Z t S
  let A := nearIndices θ (Y*D^2) Z
  let P := (E ×ˢ E).filter (fun p => p.2 < p.1)
  let val := fun u v : ℕ => t*(u-v)*(u+v)
  let key := fun p : ℕ × ℕ => (⟨val p.1 p.2,p.1-p.2⟩ : (i : ℕ) × ℕ)
  have hm : Set.MapsTo key P (A.sigma (fun k => k.divisors)) := by
    rintro ⟨u,v⟩ hp
    obtain ⟨hm,hvu⟩ := mem_filter.mp hp
    change v < u at hvu
    obtain ⟨hu,hv⟩ := mem_product.mp hm
    have huD := (mem_Icc.mp (hs (mem_filter.mp hu).1)).2
    have hpos : 0 < u-v := Nat.sub_pos_of_lt hvu
    have hu' : 0 < u := by omega
    have hval : 0 < val u v := Nat.mul_pos (Nat.mul_pos ht hpos) (by omega)
    have hsq : (u-v)*(u+v)+v^2=u^2 := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hvu.le
      simp only [Nat.add_sub_cancel_left]
      ring
    have hbound : val u v ≤ Y*D^2 := calc
      _ = t*((u-v)*(u+v)) := Nat.mul_assoc ..
      _ ≤ Y*D^2 := Nat.mul_le_mul htY ((by omega : (u-v)*(u+v) ≤ u^2).trans (Nat.pow_le_pow_left huD 2))
    obtain ⟨b,hb⟩ := (mem_filter.mp hu).2
    obtain ⟨c,hc⟩ := (mem_filter.mp hv).2
    have heq : θ*(val u v:ℝ)-((b-c:ℤ):ℝ) = (θ*t*(u:ℝ)^2-b)-(θ*t*(v:ℝ)^2-c) := by
      dsimp only [val]
      push_cast [Nat.cast_sub hvu.le]
      ring
    have hi : intDistance (θ*(val u v:ℝ)) ≤ 2/Z := calc
      _ ≤ |θ*(val u v:ℝ)-((b-c:ℤ):ℝ)| := by rw [intDistance_eq_abs_sub_round]; exact round_le ..
      _ ≤ 1/Z+1/Z := by rw [heq]; exact (abs_sub ..).trans (add_le_add hb hc)
      _ = _ := by ring
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hval,hbound⟩,hi⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _,hval.ne'⟩⟩
  have hinj : Set.InjOn key P := by
    rintro ⟨u,v⟩ hp ⟨w,z⟩ hp' he
    have hvu : v<u := (mem_filter.mp hp).2
    have hzw : z<w := (mem_filter.mp hp').2
    have hv : val u v = val w z := congrArg Sigma.fst he
    have hh : u-v=w-z := congrArg (fun k : (i : ℕ) × ℕ => k.2) he
    dsimp only [val] at hv
    rw [←hh] at hv
    have hsum := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ht (Nat.sub_pos_of_lt hvu)) hv
    exact Prod.ext (by omega) (by omega)
  have hc := card_le_card_of_injOn key hm hinj
  rw [card_sigma] at hc
  have hE : E.card ≤ S.card := card_filter_le ..
  exact (ordered_pairs_card E).trans (Nat.add_le_add hE (Nat.mul_le_mul_left 2 hc))

/-- Cost of the divisor second moment on near-integer linear frequencies. -/
def squarePairCost (N q : ℕ) (Z : ℝ) : ℝ :=
  ((2*(N:ℝ)/q+1)*(2+8*(q:ℝ)*(1+Real.log (2*(q:ℝ)))/Z))*((N:ℝ)*(1+Real.log N)^3)

private theorem hits_card_bound (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0<q) (hc : IsCoprime a (q:ℤ))
    (ha : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) (Z : ℝ) (hZ : 0<Z) (D Y t : ℕ) (ht : 0<t) (htY : t≤Y)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 D) :
    ((quadraticHits θ Z t S).card:ℝ) ≤ Real.sqrt (D+2*Real.sqrt (squarePairCost (Y*D^2) q Z)) := by
  let N := Y*D^2
  let A := nearIndices θ N Z
  let U := ∑ k ∈ A, (k.divisors.card:ℝ)
  have hU : 0 ≤ U := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hmean : (∑ k ∈ A, (k.divisors.card:ℝ)^2) ≤ (N:ℝ)*(1+Real.log N)^3 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg _)).trans
      (DivisorSquareMean.sum_card_divisors_sq_le_log N)
  have hsquare : U^2 ≤ (A.card:ℝ)*(∑ k ∈ A, (k.divisors.card:ℝ)^2) := by
    simpa [U] using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun k => (k.divisors.card:ℝ))
  have hu : U^2 ≤ squarePairCost N q Z := hsquare.trans (mul_le_mul
    (nearIndices_card θ a q hq hc ha N Z hZ) hmean (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    ((Nat.cast_nonneg _).trans (nearIndices_card θ a q hq hc ha N Z hZ)))
  have hb := (Real.le_sqrt hU ((sq_nonneg _).trans hu)).mpr hu
  have hS : S.card ≤ D := by simpa using card_le_card hs
  have hp : ((quadraticHits θ Z t S).card:ℝ)^2 ≤ S.card+2*U := by
    dsimp only [U,A,N]
    exact_mod_cast quadratic_hits_pairs θ Z D Y t ht htY S hs
  exact (Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr
    (hp.trans (add_le_add (by exact_mod_cast hS) (mul_le_mul_of_nonneg_left hb (by norm_num))))

private def badModuli (θ Z : ℝ) (Y : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Icc 1 Y).biUnion (fun t => quadraticHits θ Z t S)

private theorem badModuli_card (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0<q) (hc : IsCoprime a (q:ℤ))
    (ha : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) (Z : ℝ) (hZ : 0<Z) (D Y : ℕ)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 D) :
    ((badModuli θ Z Y S).card:ℝ) ≤ (Y:ℝ)*Real.sqrt (D+2*Real.sqrt (squarePairCost (Y*D^2) q Z)) := calc
  _ ≤ ∑ t ∈ Icc 1 Y, ((quadraticHits θ Z t S).card:ℝ) := by
    exact_mod_cast card_biUnion_le (s:=Icc 1 Y) (t:=fun t => quadraticHits θ Z t S)
  _ ≤ ∑ _t ∈ Icc 1 Y, Real.sqrt (D+2*Real.sqrt (squarePairCost (Y*D^2) q Z)) :=
    sum_le_sum (fun t ht => hits_card_bound θ a q hq hc ha Z hZ D Y t
      (mem_Icc.mp ht).1 (mem_Icc.mp ht).2 S hs)
  _ = _ := by simp

/-- Except for a quantified set of moduli, the frequency times the square of
the modulus has a reduced approximant of denominator between Y and Z. -/
theorem quadratic_minor_approximants (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0<q) (hc : IsCoprime a (q:ℤ))
    (ha : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) (D Y Z : ℕ) (hZ : 0<Z)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 D) :
    ∃ E ⊆ S, (E.card:ℝ) ≤ (Y:ℝ)*Real.sqrt (D+2*Real.sqrt (squarePairCost (Y*D^2) q Z)) ∧
      ∀ d ∈ S \ E, ∃ v : ℚ, Y ≤ v.den ∧ v.den ≤ Z ∧ IsCoprime v.num (v.den:ℤ) ∧
        |θ*(d:ℝ)^2-(v.num:ℝ)/v.den| ≤ 1/(v.den:ℝ)^2 := by
  let E := badModuli θ Z Y S
  have hES : E ⊆ S := by
    intro d hd
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp hd
    exact (mem_filter.mp ht).1
  refine ⟨E,hES,badModuli_card θ a q hq hc ha _ (by exact_mod_cast hZ) D Y S hs,?_⟩
  intro d hd'
  obtain ⟨hd,hde⟩ := mem_sdiff.mp hd'
  obtain ⟨v,hv,hvZ⟩ := Real.exists_rat_abs_sub_le_and_den_le (θ*(d:ℝ)^2) hZ
  rw [Rat.cast_def] at hv
  have hden : (0:ℝ)<v.den := by exact_mod_cast v.pos
  have hc' : IsCoprime v.num (v.den:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using v.reduced)
  have hdenY : Y ≤ v.den := by
    by_contra! h
    apply hde
    refine mem_biUnion.mpr ⟨v.den,mem_Icc.mpr ⟨v.pos,h.le⟩,mem_filter.mpr ⟨hd,v.num,?_⟩⟩
    have he : θ*v.den*(d:ℝ)^2-v.num = (θ*(d:ℝ)^2-(v.num:ℝ)/v.den)*v.den := by field_simp
    rw [he,abs_mul,abs_of_pos hden]
    calc
      _ ≤ 1/(((Z:ℝ)+1)*v.den)*v.den := mul_le_mul_of_nonneg_right hv hden.le
      _ = 1/((Z:ℝ)+1) := by field_simp
      _ ≤ 1/(Z:ℝ) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have hsmall : |θ*(d:ℝ)^2-(v.num:ℝ)/v.den| ≤ 1/(v.den:ℝ)^2 := hv.trans (by
    apply one_div_le_one_div_of_le (by positivity)
    have hlt : (v.den:ℝ) ≤ (Z:ℝ)+1 := by exact_mod_cast Nat.le_succ_of_le hvZ
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hlt hden.le)
  exact ⟨v,hdenY,hvZ,hc',hsmall⟩

/-- Type II with absolute values inside the modulus average. Dirichlet approximation
is applied separately to the square of each modulus times the common frequency. -/
theorem long_typeII_quadratic_average (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0<q) (hc : IsCoprime a (q:ℤ))
    (ha : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) (D Y Z : ℕ) (hY : 0<Y) (hZ : 0<Z)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 D) (r M K : ℕ → ℕ) (hu : ∀ d ∈ S, (r d).Coprime d)
    (hM : ∀ d ∈ S, Y ≤ M d) (hK : ∀ d ∈ S, Y ≤ K d) (hbox : ∀ d ∈ S, Z*Y ≤ M d*K d)
    (f g : ℕ → ℕ → ℂ) (hf : ∀ d ∈ S, ∀ n, ‖f d n‖ ≤ 1) (hg : ∀ d ∈ S, ∀ n, ‖g d n‖ ≤ 1)
    (B : ℝ) (hB : 0≤B) (hsize : ∀ d ∈ S, (d:ℝ)*M d*K d ≤ B) :
    (∑ d ∈ S, ‖congruenceBilinear (M d) (K d) d (r d) (f d) (g d) θ‖) ≤
      B*((D:ℝ)*Real.sqrt (18*(1+Real.log (2*(Z:ℝ)))/Y) +
        Y*Real.sqrt (D+2*Real.sqrt (squarePairCost (Y*D^2) q Z))) := by
  obtain ⟨E,hES,hE,happrox⟩ := quadratic_minor_approximants θ a q hq hc ha D Y Z hZ S hs
  let F := fun d : ℕ => ‖congruenceBilinear (M d) (K d) d (r d) (f d) (g d) θ‖
  let C := Real.sqrt (18*(1+Real.log (2*(Z:ℝ)))/Y)
  have hYr : 0<(Y:ℝ) := by exact_mod_cast hY
  have hZr : (1:ℝ)≤Z := by exact_mod_cast hZ
  have hlog : 0≤1+Real.log (2*(Z:ℝ)) := by linarith [Real.log_nonneg (show (1:ℝ) ≤ 2*Z by linarith)]
  have hgood (d : ℕ) (hd : d ∈ S \ E) : F d ≤ B*C := by
    obtain ⟨v,hdenY,hvZ,hc',hsmall⟩ := happrox d hd
    have hd := (mem_sdiff.mp hd).1
    have hlast : (v.den:ℝ) ≤ (M d:ℝ)*K d/Y := (le_div_iff₀ hYr).mpr
      (by exact_mod_cast (Nat.mul_le_mul_right Y hvZ).trans (hbox d hd))
    have hb := long_typeII_minor_saving (M d) (K d) d (r d) (hY.trans_le (hM d hd))
      (mem_Icc.mp (hs hd)).1 (hu d hd) (f d) (g d) (hf d hd) (hg d hd)
      θ v.num v.den v.pos hc' hsmall Y hYr (by exact_mod_cast hM d hd)
      (by exact_mod_cast hK d hd) (by exact_mod_cast hdenY) hlast
    have hl : Real.log (2*(v.den:ℝ)) ≤ Real.log (2*(Z:ℝ)) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast hvZ) (by norm_num))
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (Real.sqrt_nonneg _))).mp
    rw [mul_pow,show C^2 = 18*(1+Real.log (2*(Z:ℝ)))/Y from Real.sq_sqrt (by positivity)]
    apply hb.trans
    calc
      _ ≤ 18*((d:ℝ)*M d*K d)^2*(1+Real.log (2*(Z:ℝ)))/Y := by gcongr
      _ ≤ 18*B^2*(1+Real.log (2*(Z:ℝ)))/Y := by gcongr; exact hsize d hd
      _ = _ := by ring
  have he (d : ℕ) (hd : d ∈ E) : F d ≤ B :=
    (congruence_trivial (M d) (K d) d (r d) (mem_Icc.mp (hs (hES hd))).1 (hu d (hES hd))
      (f d) (g d) (hf d (hES hd)) (hg d (hES hd)) θ).trans (hsize _ (hES hd))
  have hn : ((S \ E).card:ℝ) ≤ D := by
    exact_mod_cast (card_le_card (sdiff_subset.trans hs)).trans (by simp)
  change (∑ d ∈ S, F d) ≤ _
  rw [←sum_sdiff hES]
  calc
    _ ≤ (∑ _d ∈ S \ E, B*C) + ∑ _d ∈ E, B := add_le_add (sum_le_sum hgood) (sum_le_sum he)
    _ = ((S \ E).card:ℝ)*(B*C)+(E.card:ℝ)*B := by simp
    _ ≤ (D:ℝ)*(B*C)+((Y:ℝ)*Real.sqrt (D+2*Real.sqrt (squarePairCost (Y*D^2) q Z)))*B := by
      exact add_le_add (mul_le_mul_of_nonneg_right hn (mul_nonneg hB (Real.sqrt_nonneg _)))
        (mul_le_mul_of_nonneg_right hE hB)
    _ = _ := by ring

private theorem squarePairCost_full {N q U : ℕ} {Z W : ℝ} (hN : 0<N) (hq : 0<q) (hZ : 0<Z)
    (hNU : N≤U) (hqU : q≤U) (h1 : (N:ℝ)^2/q≤W) (h2 : (N:ℝ)≤W)
    (h3 : (N:ℝ)^2/Z≤W) (h4 : (N:ℝ)*q/Z≤W) :
    squarePairCost N q Z ≤ 30*W*(1+Real.log (2*(U:ℝ)))^4 := by
  let H := 1+Real.log (2*(U:ℝ))
  have hU : (1:ℝ)≤U := by exact_mod_cast hN.trans_le hNU
  have hH : 1≤H := by dsimp [H]; linarith [Real.log_nonneg (show (1:ℝ)≤2*U by linarith)]
  have hH0 : 0≤H := by linarith
  have hW := (Nat.cast_nonneg (α:=ℝ) N).trans h2
  have hWH := le_mul_of_one_le_right hW hH
  have hqlog : 1+Real.log (2*(q:ℝ)) ≤ H := add_le_add_right (Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hqU) (by norm_num))) 1
  have hNlog : 1+Real.log (N:ℝ) ≤ H := add_le_add_right (Real.log_le_log (by positivity)
    ((by exact_mod_cast hNU : (N:ℝ)≤U).trans (by linarith))) 1
  have hNp : 0≤1+Real.log (N:ℝ) := by linarith [Real.log_nonneg (show (1:ℝ)≤N by exact_mod_cast hN)]
  have hmain : (2*(N:ℝ)/q+1)*(2+8*(q:ℝ)*(1+Real.log (2*(q:ℝ)))/Z)*N ≤ 30*W*H := calc
    _ ≤ (2*(N:ℝ)/q+1)*(2+8*(q:ℝ)*H/Z)*N := by gcongr
    _ = 4*((N:ℝ)^2/q)+2*N+16*((N:ℝ)^2/Z)*H+8*((N:ℝ)*q/Z)*H := by field_simp; ring
    _ ≤ _ := by nlinarith only [h1,h2,hWH,mul_le_mul_of_nonneg_right h3 hH0,mul_le_mul_of_nonneg_right h4 hH0]
  unfold squarePairCost
  rw [←mul_assoc]
  calc
    _ ≤ (30*W*H)*H^3 := mul_le_mul hmain (pow_le_pow_left₀ hNp hNlog 3) (pow_nonneg hNp _) (by positivity)
    _ = _ := by ring

/-- Cost of nearly integral products when the spacing denominator lies
between the local cutoff and the number of indices. -/
theorem squarePairCost_middle {N q Z : ℕ} (hZ : 0<Z) (hl : Z≤q) (hu : q≤N) :
    squarePairCost N q Z ≤ 30*((N:ℝ)^2/Z)*(1+Real.log (2*(N:ℝ)))^4 := by
  have hZ' : 0<(Z:ℝ) := by exact_mod_cast hZ
  have hq : 0<q := hZ.trans_le hl
  have hN := hq.trans_le hu
  apply squarePairCost_full hN hq hZ' le_rfl hu
  · exact div_le_div_of_nonneg_left (sq_nonneg _) hZ' (by exact_mod_cast hl)
  · apply (le_div_iff₀ hZ').mpr
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl.trans hu) (Nat.cast_nonneg _)
  · rfl
  · apply div_le_div_of_nonneg_right _ hZ'.le
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (Nat.cast_nonneg _)

/-- The residual approximation can extend up to the product of the two box
lengths: this includes denominators larger than the square of the modulus range. -/
theorem long_typeII_full_minor_average (θ : ℝ) (a : ℤ) (q : ℕ) (hc : IsCoprime a (q:ℤ))
    (ha : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) (D L Z U : ℕ) (hL : 0<L) (hD : L^6≤D)
    (hqL : L^16≤q) (hZL : L^16≤Z) (hNL : L^14≤D^2) (hqZ : q*L^14≤Z*D^2)
    (hNU : L^2*D^2≤U) (hqU : q≤U) (hZU : Z≤U)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 D) (r M K : ℕ → ℕ) (hu : ∀ d ∈ S, (r d).Coprime d)
    (hM : ∀ d ∈ S, L^2 ≤ M d) (hK : ∀ d ∈ S, L^2 ≤ K d) (hbox : ∀ d ∈ S, Z*L^2 ≤ M d*K d)
    (f g : ℕ → ℕ → ℂ) (hf : ∀ d ∈ S, ∀ n, ‖f d n‖ ≤ 1) (hg : ∀ d ∈ S, ∀ n, ‖g d n‖ ≤ 1)
    (B : ℝ) (hB : 0≤B) (hsize : ∀ d ∈ S, (d:ℝ)*M d*K d ≤ B) :
    (∑ d ∈ S, ‖congruenceBilinear (M d) (K d) d (r d) (f d) (g d) θ‖) ≤
      9*B*D*(1+Real.log (2*(U:ℝ)))/L := by
  let N := L^2*D^2
  let H := 1+Real.log (2*(U:ℝ))
  let W := (D:ℝ)^4/(L:ℝ)^12
  have hl : 0<(L:ℝ) := by exact_mod_cast hL
  have hq : 0<q := (pow_pos hL 16).trans_le hqL
  have hZ : 0<Z := (pow_pos hL 16).trans_le hZL
  have hN : 0<N := Nat.mul_pos (pow_pos hL _) (pow_pos ((pow_pos hL _).trans_le hD) _)
  have hU : (1:ℝ)≤U := by exact_mod_cast hq.trans_le hqU
  have hH : 1≤H := by dsimp [H]; linarith [Real.log_nonneg (show (1:ℝ)≤2*U by linarith)]
  have hH0 : 0≤H := by linarith
  have h1 (v : ℕ) (hv : L^16≤v) : (N:ℝ)^2/v≤W := calc
    _ ≤ (N:ℝ)^2/(L:ℝ)^16 := div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hl _) (by exact_mod_cast hv)
    _ = _ := by dsimp [N,W]; push_cast; field_simp
  have h2 : (N:ℝ)≤W := by
    apply (le_div_iff₀ (pow_pos hl 12)).mpr
    dsimp [N]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right (show (L:ℝ)^14≤(D:ℝ)^2 by exact_mod_cast hNL) (sq_nonneg (D:ℝ))]
  have h4 : (N:ℝ)*q/Z≤W := by
    dsimp [N,W]
    push_cast
    apply (div_le_div_iff₀ (by exact_mod_cast hZ) (pow_pos hl 12)).mpr
    have hh : (q:ℝ)*(L:ℝ)^14≤(Z:ℝ)*(D:ℝ)^2 := by exact_mod_cast hqZ
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (D:ℝ))]
  have hcst := squarePairCost_full hN hq (by exact_mod_cast hZ : 0<(Z:ℝ)) hNU hqU (h1 q hqL) h2 (h1 Z hZL) h4
  have he : Real.sqrt (squarePairCost N q Z) ≤ 6*(D:ℝ)^2*H^2/(L:ℝ)^6 := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    apply hcst.trans
    change 30*((D:ℝ)^4/(L:ℝ)^12)*H^4 ≤ _
    field_simp
    nlinarith only [pow_nonneg (Nat.cast_nonneg (α:=ℝ) D) 4,mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) D) 4) (pow_nonneg hH0 4)]
  have hDh : (D:ℝ)*(L:ℝ)^6 ≤ (D:ℝ)^2*H^2 := calc
    _ ≤ (D:ℝ)*D := mul_le_mul_of_nonneg_left (by exact_mod_cast hD) (Nat.cast_nonneg _)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ hH : 1≤H^2) (sq_nonneg (D:ℝ))]
  have hb : Real.sqrt (D+2*Real.sqrt (squarePairCost N q Z)) ≤ 4*(D:ℝ)*H/(L:ℝ)^3 := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    apply (add_le_add_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤2)) (D:ℝ)).trans
    field_simp
    nlinarith only [hDh,mul_nonneg (sq_nonneg (D:ℝ)) (sq_nonneg H)]
  have hlog : 1+Real.log (2*(Z:ℝ)) ≤ H := add_le_add_right (Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hZU) (by norm_num))) 1
  have hg' : Real.sqrt (18*(1+Real.log (2*(Z:ℝ)))/(L:ℝ)^2) ≤ 5*H/L := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hH hH0]
  have hh := long_typeII_quadratic_average θ a q hq hc ha D (L^2) Z (pow_pos hL _) hZ
    S hs r M K hu hM hK hbox f g hf hg B hB hsize
  push_cast at hh
  apply hh.trans
  change B*((D:ℝ)*_+(L:ℝ)^2*Real.sqrt (D+2*Real.sqrt (squarePairCost N q Z))) ≤ _
  calc
    _ ≤ B*((D:ℝ)*(5*H/L)+(L:ℝ)^2*(4*(D:ℝ)*H/(L:ℝ)^3)) := by gcongr
    _ = _ := by dsimp [H]; field_simp; ring

/-- A power saving for long moduli. If the two residual box lengths exceed L squared
and their product exceeds L to the eighteenth, the excluded moduli cost the same
order as the nonresonant boxes. The rational approximation has its ordinary width. -/
theorem long_typeII_averaged_saving (θ : ℝ) (a : ℤ) (q : ℕ) (hc : IsCoprime a (q:ℤ))
    (ha : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) (D L : ℕ) (hL : 0<L) (hD : L^6≤D)
    (hleft : L^16≤q) (hright : q≤L^2*D^2)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 D) (r M K : ℕ → ℕ) (hu : ∀ d ∈ S, (r d).Coprime d)
    (hM : ∀ d ∈ S, L^2 ≤ M d) (hK : ∀ d ∈ S, L^2 ≤ K d) (hbox : ∀ d ∈ S, L^18 ≤ M d*K d)
    (f g : ℕ → ℕ → ℂ) (hf : ∀ d ∈ S, ∀ n, ‖f d n‖ ≤ 1) (hg : ∀ d ∈ S, ∀ n, ‖g d n‖ ≤ 1)
    (B : ℝ) (hB : 0≤B) (hsize : ∀ d ∈ S, (d:ℝ)*M d*K d ≤ B) :
    (∑ d ∈ S, ‖congruenceBilinear (M d) (K d) d (r d) (f d) (g d) θ‖) ≤
      9*B*D*(1+Real.log (2*(L:ℝ)^2*D^2))/L := by
  have hNL : L^14≤D^2 := by
    apply Nat.le_of_mul_le_mul_left (c:=L^2) _ (pow_pos hL _)
    simpa only [←pow_add] using hleft.trans hright
  have hqZ : q*L^14≤L^16*D^2 := calc
    _ ≤ (L^2*D^2)*L^14 := Nat.mul_le_mul_right _ hright
    _ = _ := by ring
  have hh := long_typeII_full_minor_average θ a q hc ha D L (L^16) (L^2*D^2) hL hD hleft le_rfl
    hNL hqZ le_rfl hright (hleft.trans hright) S hs r M K hu hM hK
    (fun d hd => by simpa only [←pow_add] using hbox d hd) f g hf hg B hB hsize
  simpa only [Nat.cast_mul,Nat.cast_pow,mul_assoc] using hh

/-- The rectangle in the Type II sum, before splitting its variables into residue classes. -/
def dyadicBilinear (V T d r : ℕ) (f g : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ v ∈ Ioc (V/2) V, ∑ n ∈ Ioc (T/2) T, if Nat.ModEq d (v*n) r then
    f v*g n*HyperbolaCorrelation.phase (θ*v*n) else 0

private def window (V : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ := if n ∈ Ioc (V/2) V then f n else 0

private theorem window_norm {V : ℕ} {f : ℕ → ℂ} (hf : ∀ n ∈ Ioc (V/2) V, ‖f n‖ ≤ 1) (n : ℕ) :
    ‖window V f n‖ ≤ 1 := by
  by_cases h : n ∈ Ioc (V/2) V <;> simp [window,h,hf]

private theorem cover_window (V d : ℕ) (hd : 0<d) : Ioc (V/2) V ⊆ range ((V/d+1)*d) := by
  intro n hn
  rw [mem_range,mul_comm]
  exact (mem_Ioc.mp hn).2.trans_lt (Nat.lt_mul_div_succ V hd)

private theorem dyadic_as_box (V T d r : ℕ) (hd : 0<d) (f g : ℕ → ℂ) (θ : ℝ) :
    dyadicBilinear V T d r f g θ =
      congruenceBilinear (V/d+1) (T/d+1) d r (window V f) (window T g) θ := by
  unfold dyadicBilinear congruenceBilinear
  symm
  calc
    _ = ∑ v ∈ Ioc (V/2) V, ∑ n ∈ range ((T/d+1)*d), if Nat.ModEq d (v*n) r then
        window V f v*window T g n*HyperbolaCorrelation.phase (θ*v*n) else 0 := by
      apply (sum_subset (cover_window V d hd) _).symm
      intro v _ hv
      exact sum_eq_zero (fun n _ => by simp [window,hv])
    _ = _ := by
      apply sum_congr rfl
      intro v hv
      rw [show window V f v = f v from ite_eq_left hv]
      apply Eq.trans (sum_subset (s₁:=Ioc (T/2) T) (cover_window T d hd) (by
        intro n _ hn
        simp [window,hn])).symm
      apply sum_congr rfl
      intro n hn
      rw [show window T g n = g n from ite_eq_left hn]

/-- In the balanced range the sum over long moduli is bounded at the scale of
the original rectangle, with independent coefficients on both variables. -/
private theorem dyadic_at_cutoff (θ : ℝ) (a : ℤ) (q : ℕ) (hc : IsCoprime a (q:ℤ))
    (ha : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) (D L V T Z U : ℕ) (hL : 0<L) (hD : L^6≤D)
    (hleft : L^16≤q) (hZL : L^16≤Z) (hNL : L^14≤D^2) (hqZ : q*L^14≤Z*D^2)
    (hNU : L^2*D^2≤U) (hqU : q≤U) (hZU : Z≤U) (hV : L^2*D≤V) (hT : L^2*D≤T) (harea : Z*L^2*D^2≤V*T)
    (S : Finset ℕ) (hs : S ⊆ Ioc (D/4) D) (r : ℕ → ℕ) (hu : ∀ d ∈ S, (r d).Coprime d)
    (f g : ℕ → ℂ) (hf : ∀ v ∈ Ioc (V/2) V, ‖f v‖ ≤ 1) (hg : ∀ n ∈ Ioc (T/2) T, ‖g n‖ ≤ 1) :
    (∑ d ∈ S, ‖dyadicBilinear V T d (r d) f g θ‖) ≤
      144*(V:ℝ)*T*(1+Real.log (2*(U:ℝ)))/L := by
  let M := fun d : ℕ => V/d+1
  let K := fun d : ℕ => T/d+1
  have hd0 : 0<D := (pow_pos hL 6).trans_le hD
  have hsub : S ⊆ Icc 1 D := by
    intro d hd
    obtain ⟨h,hh⟩ := mem_Ioc.mp (hs hd)
    exact mem_Icc.mpr ⟨by omega,hh⟩
  have hlo (d : ℕ) (hd : d ∈ S) (N : ℕ) (hN : L^2*D≤N) : L^2 ≤ N/d+1 := by
    obtain ⟨hd0,hdD⟩ := mem_Icc.mp (hsub hd)
    exact (Nat.le_div_iff_mul_le hd0).mpr ((Nat.mul_le_mul_left _ hdD).trans hN) |>.trans (Nat.le_succ _)
  have hdim (N d : ℕ) (hd : d ∈ S) (hN : L^2*D ≤ N) : (N/d+1)*d ≤ 2*N := by
    have hdN := ((mem_Icc.mp (hsub hd)).2.trans (Nat.le_mul_of_pos_left D (pow_pos hL 2))).trans hN
    rw [Nat.succ_mul]
    linarith only [Nat.div_mul_le_self N d,hdN]
  have hsize (d : ℕ) (hd : d ∈ S) : (d:ℝ)*M d*K d ≤ 16*(V:ℝ)*T/D := by
    have hd4 : D ≤ 4*d := by have ht := (mem_Ioc.mp (hs hd)).1; omega
    have hrect : (M d*d)*(K d*d) ≤ (2*V)*(2*T) := Nat.mul_le_mul (hdim V d hd hV) (hdim T d hd hT)
    apply (le_div_iff₀ (by exact_mod_cast hd0 : 0<(D:ℝ))).mpr
    exact_mod_cast (calc
      d*M d*K d*D ≤ d*M d*K d*(4*d) := Nat.mul_le_mul_left _ hd4
      _ = 4*((M d*d)*(K d*d)) := by ring
      _ ≤ 4*((2*V)*(2*T)) := Nat.mul_le_mul_left _ hrect
      _ = 16*V*T := by ring)
  have hbox (d : ℕ) (hd : d ∈ S) : Z*L^2 ≤ M d*K d := by
    obtain ⟨hd1,hdD⟩ := mem_Icc.mp (hsub hd)
    have hcover (N : ℕ) : N ≤ (N/d+1)*D := calc
      _ ≤ (N/d+1)*d := by simpa only [mul_comm] using (Nat.lt_mul_div_succ N hd1).le
      _ ≤ _ := Nat.mul_le_mul_left _ hdD
    apply Nat.le_of_mul_le_mul_right (c:=D^2) _ (pow_pos hd0 _)
    exact harea.trans ((Nat.mul_le_mul (hcover V) (hcover T)).trans_eq (by dsimp [M,K]; ring))
  have hh := long_typeII_full_minor_average θ a q hc ha D L Z U hL hD hleft hZL hNL hqZ hNU hqU hZU
    S hsub r M K hu (fun d hd => hlo d hd V hV) (fun d hd => hlo d hd T hT) hbox
    (fun _ => window V f) (fun _ => window T g) (fun _ _ => window_norm hf)
    (fun _ _ => window_norm hg) (16*(V:ℝ)*T/D) (by positivity) hsize
  calc
    _ = ∑ d ∈ S, ‖congruenceBilinear (M d) (K d) d (r d) (window V f) (window T g) θ‖ :=
      sum_congr rfl (fun d hd => congrArg norm (dyadic_as_box V T d (r d) (mem_Icc.mp (hsub hd)).1 f g θ))
    _ ≤ _ := hh.trans_eq (by field_simp; ring)

/-- In the balanced range the sum over long moduli is bounded at the scale of
the original rectangle, with independent coefficients on both variables. -/
theorem dyadic_long_average (θ : ℝ) (a : ℤ) (q : ℕ) (hc : IsCoprime a (q:ℤ))
    (ha : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) (D L V T : ℕ) (hL : 0<L) (hD : L^6≤D)
    (hleft : L^16≤q) (hright : q≤L^2*D^2) (hV : L^9*D≤V) (hT : L^9*D≤T)
    (S : Finset ℕ) (hs : S ⊆ Ioc (D/4) D) (r : ℕ → ℕ) (hu : ∀ d ∈ S, (r d).Coprime d)
    (f g : ℕ → ℂ) (hf : ∀ v ∈ Ioc (V/2) V, ‖f v‖ ≤ 1) (hg : ∀ n ∈ Ioc (T/2) T, ‖g n‖ ≤ 1) :
    (∑ d ∈ S, ‖dyadicBilinear V T d (r d) f g θ‖) ≤
      144*(V:ℝ)*T*(1+Real.log (2*(L:ℝ)^2*D^2))/L := by
  have hNL : L^14≤D^2 := by
    apply Nat.le_of_mul_le_mul_left (c:=L^2) _ (pow_pos hL _)
    simpa only [←pow_add] using hleft.trans hright
  have hqZ : q*L^14≤L^16*D^2 := calc
    _ ≤ (L^2*D^2)*L^14 := Nat.mul_le_mul_right _ hright
    _ = _ := by ring
  have harea : L^16*L^2*D^2≤V*T := (show L^16*L^2*D^2=(L^9*D)*(L^9*D) by ring).le.trans (Nat.mul_le_mul hV hT)
  have hL9 := Nat.mul_le_mul_right D (Nat.pow_le_pow_right hL (by decide : 2≤9))
  have hh := dyadic_at_cutoff θ a q hc ha D L V T (L^16) (L^2*D^2) hL hD hleft le_rfl hNL hqZ
    le_rfl hright (hleft.trans hright) (hL9.trans hV) (hL9.trans hT) harea S hs r hu f g hf hg
  simpa only [Nat.cast_mul,Nat.cast_pow,mul_assoc] using hh

/-- The whole minor-denominator interval for a dyadic long-modulus rectangle.
The residual cutoff is chosen from the two original side lengths and the modulus,
and is independent of the approximating denominator. -/
theorem dyadic_all_minor_denominators (θ : ℝ) (a : ℤ) (q : ℕ) (hc : IsCoprime a (q:ℤ))
    (ha : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) (D L V T : ℕ) (hL : 0<L) (hD : L^7≤D)
    (hleft : L^16≤q) (hright : 2*q*L^16≤V*T)
    (hV : L^2*D≤V) (hT : L^2*D≤T) (harea : L^18*D^2≤V*T)
    (S : Finset ℕ) (hs : S ⊆ Ioc (D/4) D) (r : ℕ → ℕ) (hu : ∀ d ∈ S, (r d).Coprime d)
    (f g : ℕ → ℂ) (hf : ∀ v ∈ Ioc (V/2) V, ‖f v‖ ≤ 1) (hg : ∀ n ∈ Ioc (T/2) T, ‖g n‖ ≤ 1) :
    (∑ d ∈ S, ‖dyadicBilinear V T d (r d) f g θ‖) ≤
      144*(V:ℝ)*T*(1+Real.log (2*(V*T:ℕ)))/L := by
  let A := D^2*L^2
  let Z := V*T/A
  have hDp : 0<D := (pow_pos hL _).trans_le hD
  have hA : 0<A := Nat.mul_pos (pow_pos hDp _) (pow_pos hL _)
  have hZ : L^16≤Z := (Nat.le_div_iff_mul_le hA).mpr
    ((show L^16*A=L^18*D^2 by dsimp [A]; ring).le.trans harea)
  have hz : 0<Z := (pow_pos hL _).trans_le hZ
  have hZB : V*T ≤ (2*Z)*A := calc
    _ ≤ (Z+1)*A := by simpa only [Z,mul_comm A] using (Nat.lt_mul_div_succ (V*T) hA).le
    _ ≤ _ := Nat.mul_le_mul_right A (by omega)
  have hqZ : q*L^14≤Z*D^2 := by
    apply Nat.le_of_mul_le_mul_right (c:=2*L^2) _ (by positivity)
    calc
      _ = 2*q*L^16 := by ring
      _ ≤ V*T := hright
      _ ≤ (2*Z)*A := hZB
      _ = _ := by dsimp [A]; ring
  have hZU := Nat.div_le_self (V*T) A
  have hNL : L^14≤D^2 := (show L^14=(L^7)^2 by ring).le.trans (Nat.pow_le_pow_left hD 2)
  have hU := (Nat.mul_le_mul_right (D^2) (Nat.pow_le_pow_right hL (by decide : 2≤18))).trans harea
  have hqU : q≤V*T := ((by omega : q≤2*q).trans (Nat.le_mul_of_pos_right _ (pow_pos hL 16))).trans hright
  have hbox : Z*L^2*D^2≤V*T := (show Z*L^2*D^2=Z*A by dsimp [A]; ring).le.trans (Nat.div_mul_le_self (V*T) A)
  exact dyadic_at_cutoff θ a q hc ha D L V T Z (V*T) hL ((Nat.pow_le_pow_right hL (by decide : 6≤7)).trans hD)
    hleft hZ hNL hqZ hU hqU hZU hV hT hbox S hs r hu f g hf hg

private theorem dyadic_rescale (V T d r : ℕ) (f g : ℕ → ℂ) (θ : ℝ) {W : ℝ} (hW : 0<W) :
    dyadicBilinear V T d r f g θ = (W:ℂ)^2 *
      dyadicBilinear V T d r (fun n => f n/W) (fun n => g n/W) θ := by
  have hw : (W:ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  unfold dyadicBilinear
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  split_ifs
  · field_simp
  · simp

private theorem factor_multiplicity (A B : ℕ) (P : Finset (ℕ × ℕ))
    (hP : P ⊆ Ioc (A/2) A ×ˢ Ioc (B/2) B) (d : ℕ) :
    (P.filter (fun p => p.1*p.2=d)).card ≤ d.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨i,j⟩ hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hi,hj⟩ := mem_product.mp (hP hp)
    change i*j=d at he
    have hi' := (mem_Ioc.mp hi).1
    have hj' := (mem_Ioc.mp hj).1
    exact Nat.mem_divisors.mpr ⟨⟨j,he.symm⟩,he ▸ (Nat.mul_pos (by omega) (by omega)).ne'⟩
  · rintro ⟨u,v⟩ h ⟨w,z⟩ h' he
    change u=w at he
    subst w
    have hv : u*v=d := (mem_filter.mp h).2
    have hz : u*z=d := (mem_filter.mp h').2
    have hu := (mem_Ioc.mp (mem_product.mp (hP (mem_filter.mp h).1)).1).1
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (by omega : 0<u) (hv.trans hz.symm))

private theorem factor_average_transfer (θ : ℝ) (A B V T : ℕ) (H : ℝ)
    (P : Finset (ℕ × ℕ)) (hP : P ⊆ Ioc (A/2) A ×ˢ Ioc (B/2) B)
    (r : ℕ → ℕ) (hu : ∀ p ∈ P, (r (p.1*p.2)).Coprime (p.1*p.2))
    (havg : ∀ S : Finset ℕ, S ⊆ Ioc (A*B/4) (A*B) → (∀ d ∈ S, (r d).Coprime d) →
      ∀ u v : ℕ → ℂ, (∀ k ∈ Ioc (V/2) V, ‖u k‖ ≤ 1) → (∀ k ∈ Ioc (T/2) T, ‖v k‖ ≤ 1) →
      (∑ d ∈ S, ‖dyadicBilinear V T d (r d) u v θ‖) ≤ H)
    (f g : ℕ → ℂ) (W J : ℝ) (hW : 0<W) (hJ : 0≤J)
    (hf : ∀ v ∈ Ioc (V/2) V, ‖f v‖ ≤ W) (hg : ∀ n ∈ Ioc (T/2) T, ‖g n‖ ≤ W)
    (hmult : ∀ p ∈ P, ((p.1*p.2).divisors.card:ℝ) ≤ J) :
    (∑ p ∈ P, ‖dyadicBilinear V T (p.1*p.2) (r (p.1*p.2)) f g θ‖) ≤
      J*W^2*H := by
  let d := fun p : ℕ × ℕ => p.1*p.2
  let S := P.image d
  let F := fun k => ‖dyadicBilinear V T k (r k) (fun v => f v/W) (fun n => g n/W) θ‖
  have hmap (p : ℕ × ℕ) (hp : p ∈ P) : d p ∈ S := mem_image_of_mem _ hp
  have hs : S ⊆ Ioc (A*B/4) (A*B) := by
    intro k hk
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.mp hk
    obtain ⟨hu,hv⟩ := mem_product.mp (hP hp)
    obtain ⟨hu₀,hu₁⟩ := mem_Ioc.mp hu
    obtain ⟨hv₀,hv₁⟩ := mem_Ioc.mp hv
    change A/2<u at hu₀
    change B/2<v at hv₀
    have h' : A*B < 4*(u*v) := calc
      _ ≤ A*(2*v) := Nat.mul_le_mul_left _ (by omega)
      _ < (2*u)*(2*v) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = _ := by ring
    exact mem_Ioc.mpr ⟨by dsimp [d]; omega,Nat.mul_le_mul hu₁ hv₁⟩
  have hnorm {N : ℕ} {b : ℕ → ℂ} (hb : ∀ n ∈ Ioc (N/2) N, ‖b n‖≤W) (n : ℕ) (hn : n ∈ Ioc (N/2) N) :
      ‖b n/(W:ℂ)‖≤1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hW,div_le_one hW]
    exact hb n hn
  have hb := havg S hs
    (fun k hk => by obtain ⟨p,hp,rfl⟩ := mem_image.mp hk; exact hu p hp)
    (fun v => f v/W) (fun n => g n/W) (hnorm hf) (hnorm hg)
  have hsum : (∑ p ∈ P, F (d p)) ≤ J* ∑ k ∈ S, F k := by
    rw [←sum_fiberwise_of_maps_to hmap (fun p => F (d p)),mul_sum]
    apply sum_le_sum
    intro k hk
    obtain ⟨p,hp,hk'⟩ := mem_image.mp hk
    have hcard : ((P.filter (fun p => d p=k)).card:ℝ) ≤ J :=
      (by exact_mod_cast factor_multiplicity A B P hP k : ((P.filter (fun p => d p=k)).card:ℝ) ≤ k.divisors.card).trans
        (hk' ▸ hmult p hp)
    calc
      _ = ∑ _p ∈ P.filter (fun p => d p=k), F k := sum_congr rfl (fun p h => congrArg F (mem_filter.mp h).2)
      _ = ((P.filter (fun p => d p=k)).card:ℝ)*F k := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (norm_nonneg _)
  calc
    _ = W^2* ∑ p ∈ P, F (d p) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [dyadic_rescale V T (d p) (r (d p)) f g θ hW,norm_mul,norm_pow,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hW]
    _ ≤ W^2*(J*H) :=
      mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hb hJ)) (sq_nonneg W)
    _ = _ := by ring

/-- The absolute value is taken separately for each ordered pair of modulus factors,
as in the Type II sum (5.16). The coefficient and divisor bounds are explicit. -/
theorem dyadic_factored_average (θ : ℝ) (a : ℤ) (q : ℕ) (hc : IsCoprime a (q:ℤ))
    (ha : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) (A B L V T : ℕ) (hL : 0<L) (hD : L^6≤A*B)
    (hleft : L^16≤q) (hright : q≤L^2*(A*B)^2) (hV : L^9*(A*B)≤V) (hT : L^9*(A*B)≤T)
    (P : Finset (ℕ × ℕ)) (hP : P ⊆ Ioc (A/2) A ×ˢ Ioc (B/2) B)
    (r : ℕ → ℕ) (hu : ∀ p ∈ P, (r (p.1*p.2)).Coprime (p.1*p.2))
    (f g : ℕ → ℂ) (W J : ℝ) (hW : 0<W) (hJ : 0≤J)
    (hf : ∀ v ∈ Ioc (V/2) V, ‖f v‖ ≤ W) (hg : ∀ n ∈ Ioc (T/2) T, ‖g n‖ ≤ W)
    (hmult : ∀ p ∈ P, ((p.1*p.2).divisors.card:ℝ) ≤ J) :
    (∑ p ∈ P, ‖dyadicBilinear V T (p.1*p.2) (r (p.1*p.2)) f g θ‖) ≤
      J*W^2*(144*(V:ℝ)*T*(1+Real.log (2*(L:ℝ)^2*(A*B:ℕ)^2))/L) := by
  apply factor_average_transfer θ A B V T _ P hP r hu _ f g W J hW hJ hf hg hmult
  intro S hs hcop u v
  exact dyadic_long_average θ a q hc ha (A*B) L V T hL hD hleft hright hV hT S hs r hcop u v

/-- Factored divisor weights over the full two-sided range of minor denominators. -/
theorem factored_all_minor_denominators (θ : ℝ) (a : ℤ) (q : ℕ) (hc : IsCoprime a (q:ℤ))
    (ha : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) (A B L V T : ℕ) (hL : 0<L) (hD : L^7≤A*B)
    (hleft : L^16≤q) (hright : 2*q*L^16≤V*T)
    (hV : L^2*(A*B)≤V) (hT : L^2*(A*B)≤T) (harea : L^18*(A*B)^2≤V*T)
    (P : Finset (ℕ × ℕ)) (hP : P ⊆ Ioc (A/2) A ×ˢ Ioc (B/2) B)
    (r : ℕ → ℕ) (hu : ∀ p ∈ P, (r (p.1*p.2)).Coprime (p.1*p.2))
    (f g : ℕ → ℂ) (W J : ℝ) (hW : 0<W) (hJ : 0≤J)
    (hf : ∀ v ∈ Ioc (V/2) V, ‖f v‖ ≤ W) (hg : ∀ n ∈ Ioc (T/2) T, ‖g n‖ ≤ W)
    (hmult : ∀ p ∈ P, ((p.1*p.2).divisors.card:ℝ) ≤ J) :
    (∑ p ∈ P, ‖dyadicBilinear V T (p.1*p.2) (r (p.1*p.2)) f g θ‖) ≤
      J*W^2*(144*(V:ℝ)*T*(1+Real.log (2*(V*T:ℕ)))/L) := by
  apply factor_average_transfer θ A B V T _ P hP r hu _ f g W J hW hJ hf hg hmult
  intro S hs hcop u v
  exact dyadic_all_minor_denominators θ a q hc ha (A*B) L V T hL hD hleft hright hV hT harea S hs r hcop u v

def DyadicScale (X : ℕ) (e : ℝ) (n : ℕ) : Prop :=
  (X:ℝ)^e ≤ 2*n ∧ (n:ℝ) ≤ 2*(X:ℝ)^e

private theorem eventually_power_gap {u v : ℝ} (h : u<v) (c : ℝ) :
    ∀ᶠ X : ℕ in Filter.atTop, c*(X:ℝ)^u ≤ (X:ℝ)^v := by
  have ht := ((tendsto_rpow_atTop (sub_pos.mpr h)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop c
  filter_upwards [ht,Filter.eventually_ge_atTop (1:ℕ)] with X hX h1
  have hx : 0<(X:ℝ) := by exact_mod_cast h1
  have hh := mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg hx.le u)
  simpa only [Function.comp_apply,←Real.rpow_add hx,sub_add_cancel] using hh

private theorem central_scales :
    ∀ᶠ X : ℕ in Filter.atTop, ∃ L : ℕ, 0<L ∧ (X:ℝ)^(1/120:ℝ) ≤ 2*L ∧ L≤X ∧
      ∀ D q V T : ℕ, DyadicScale X (2/5) D → DyadicScale X (1/3) q →
      DyadicScale X (1/2) V → DyadicScale X (1/2) T →
      L^6≤D ∧ L^16≤q ∧ q≤L^2*D^2 ∧ L^9*D≤V ∧ L^9*D≤T ∧
      D≤X ∧ V≤X ∧ T≤X ∧ (V:ℝ)*T≤4*X := by
  have hroot := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/120)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  filter_upwards [hroot,Filter.eventually_ge_atTop (2:ℕ),
    eventually_power_gap (by norm_num : (6:ℝ)/120<2/5) 2,
    eventually_power_gap (by norm_num : (16:ℝ)/120<1/3) 2,
    eventually_power_gap (by norm_num : (1:ℝ)/3<2/5) 4,
    eventually_power_gap (by norm_num : (9:ℝ)/120+2/5<1/2) 4,
    eventually_power_gap (by norm_num : (2:ℝ)/5<1) 2,
    eventually_power_gap (by norm_num : (1:ℝ)/2<1) 2] with X hroot hX h6 h16 hq h9 hDx hVx
  let x := (X:ℝ)
  let L := ⌊x^(1/120:ℝ)⌋₊
  change 2≤x^(1/120:ℝ) at hroot
  have hx : (1:ℝ)≤x := by dsimp [x]; exact_mod_cast (by omega : 1≤X)
  have hx0 : 0<x := by linarith
  have hL0 : 1≤L := Nat.le_floor (by linarith)
  have hlu : (L:ℝ)≤x^(1/120:ℝ) := Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hll := Nat.lt_floor_add_one (x^(1/120:ℝ))
  have hlower : x^(1/120:ℝ)≤2*L := by dsimp only [L]; linarith
  have hlX : L≤X := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact hlu.trans ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)/120≤1)).trans_eq (Real.rpow_one _))
  refine ⟨L,hL0,hlower,hlX,?_⟩
  intro D q V T hD hQ hV hT
  have hp (k : ℕ) : (L:ℝ)^k ≤ x^((k:ℝ)/120) := calc
    _ ≤ (x^(1/120:ℝ))^k := pow_le_pow_left₀ (Nat.cast_nonneg _) hlu _
    _ = _ := by rw [←Real.rpow_mul_natCast hx0.le]; congr 1; ring
  have hLD : L^6≤D := by exact_mod_cast (show (L:ℝ)^6≤D by linarith [hp 6,hD.1])
  have hLQ : L^16≤q := by exact_mod_cast (show (L:ℝ)^16≤q by linarith [hp 16,hQ.1])
  have hQD : q≤D := by exact_mod_cast (show (q:ℝ)≤D by linarith [hQ.2,hD.1])
  have hd : 0<D := (pow_pos hL0 _).trans_le hLD
  have h2 : q≤L^2*D^2 := hQD.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) D).trans
    (Nat.le_mul_of_pos_left _ (pow_pos hL0 2)))
  have hlen (N : ℕ) (hN : DyadicScale X (1/2) N) : L^9*D≤N := by
    have hm : (L:ℝ)^9*D ≤ 2*x^(9/120+2/5:ℝ) := calc
      _ ≤ x^(9/120:ℝ)*(2*x^(2/5:ℝ)) := mul_le_mul (hp 9) hD.2 (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [Real.rpow_add hx0]; ring
    exact_mod_cast (show (L:ℝ)^9*D≤N by linarith [hN.1])
  have hVT : (V:ℝ)*T≤4*X := calc
    _ ≤ (2*x^(1/2:ℝ))*(2*x^(1/2:ℝ)) := mul_le_mul hV.2 hT.2 (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [show (2*x^(1/2:ℝ))*(2*x^(1/2:ℝ))=4*(x^(1/2:ℝ)*x^(1/2:ℝ)) by ring,
      ←Real.rpow_add hx0]; norm_num [x]
  rw [Real.rpow_one] at hDx hVx
  exact ⟨hLD,hLQ,h2,hlen V hV,hlen T hT,by exact_mod_cast hD.2.trans hDx,
    by exact_mod_cast hV.2.trans hVx,by exact_mod_cast hT.2.trans hVx,hVT⟩

private theorem log_scale_bound {x : ℝ} (hx : 1≤x) : 1+Real.log x ≤ 1801*x^(1/1800:ℝ) := by
  have hp := Real.one_le_rpow hx (by norm_num : (0:ℝ)≤1/1800)
  have hx0 : 0<x := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1/1800:ℝ))
  rw [Real.log_rpow hx0] at h
  linarith

/-- The coefficient class arising in the two bilinear sums of the sieve decomposition. -/
def SieveCoefficient (f : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 0<n → ‖f n‖ ≤ (n.divisors.card:ℝ)*(1+Real.log n)

/-- Uniform power saving on the balanced boxes with modulus of size X to the
two fifths and denominator of size X to the one third. Both ordered modulus
factors and the divisor-bounded coefficients are included. -/
theorem central_typeII_average :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in Filter.atTop, ∀ A B q V T : ℕ,
      DyadicScale X (2/5) (A*B) → DyadicScale X (1/3) q →
      DyadicScale X (1/2) V → DyadicScale X (1/2) T →
      ∀ θ : ℝ, ∀ a : ℤ, IsCoprime a (q:ℤ) → |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 →
      ∀ P : Finset (ℕ × ℕ), P ⊆ Ioc (A/2) A ×ˢ Ioc (B/2) B →
      ∀ r : ℕ → ℕ, (∀ p ∈ P, (r (p.1*p.2)).Coprime (p.1*p.2)) →
      ∀ f g : ℕ → ℂ, SieveCoefficient f → SieveCoefficient g →
      (∑ p ∈ P, ‖dyadicBilinear V T (p.1*p.2) (r (p.1*p.2)) f g θ‖) ≤
        C*(X:ℝ)^(199/200:ℝ) := by
  obtain ⟨J,hJ,hτ⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow (by norm_num : (0:ℝ)<1/1800)
  let C := 2*J*(1801*J)^2*576*9005
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [central_scales,Filter.eventually_ge_atTop (2:ℕ)] with X hsc hX
  obtain ⟨L,hL,hfloor,hLX,hscale⟩ := hsc
  intro A B q V T hD hq hV hT θ a hc ha P hP r hu f g hf hg
  obtain ⟨hLD,hLq,hqL,hLV,hLT,hDx,hVx,hTx,hsize⟩ := hscale _ _ _ _ hD hq hV hT
  let x := (X:ℝ)
  let z := x^(1/1800:ℝ)
  have hx : (2:ℝ)≤x := by dsimp only [x]; exact_mod_cast hX
  have hx0 : 0<x := by linarith
  have hz : 0<z := Real.rpow_pos_of_pos hx0 _
  have hlog : 1+Real.log x ≤ 1801*z := log_scale_bound (by linarith)
  have hdiv (n : ℕ) (hpos : 0<n) (hn : n≤X) : (n.divisors.card:ℝ) ≤ J*z := (hτ n hpos.ne').trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn : (n:ℝ)≤X)
      (by norm_num)) hJ.le)
  have hcoeff (u : ℕ → ℂ) (hub : SieveCoefficient u) (N : ℕ) (hNX : N≤X) (n : ℕ) (hn : n ∈ Ioc (N/2) N) :
      ‖u n‖≤(1801*J)*z^2 := by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    have hn0 : 0<n := by omega
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hn0
    have hln : 1+Real.log n ≤ 1801*z := (add_le_add_right (Real.log_le_log (by positivity)
      (by exact_mod_cast h₂.trans hNX : (n:ℝ)≤X)) 1).trans hlog
    calc
      _ ≤ (n.divisors.card:ℝ)*(1+Real.log n) := hub n hn0
      _ ≤ (J*z)*(1801*z) := mul_le_mul (hdiv _ hn0 (h₂.trans hNX)) hln
        (by linarith [Real.log_nonneg hn1]) (by positivity)
      _ = _ := by ring
  have hprod (p : ℕ × ℕ) (hp : p ∈ P) : ((p.1*p.2).divisors.card:ℝ) ≤ J*z := by
    obtain ⟨hi,hj⟩ := mem_product.mp (hP hp)
    obtain ⟨hi₀,hi₁⟩ := mem_Ioc.mp hi
    obtain ⟨hj₀,hj₁⟩ := mem_Ioc.mp hj
    exact hdiv _ (Nat.mul_pos (by omega) (by omega)) ((Nat.mul_le_mul hi₁ hj₁).trans hDx)
  have hb := dyadic_factored_average θ a q hc ha A B L V T hL hLD hLq hqL hLV hLT P hP r hu f g
    ((1801*J)*z^2) (J*z) (by positivity) (by positivity) (hcoeff f hf V hVx) (hcoeff g hg T hTx) hprod
  have hDpos := (pow_pos hL 6).trans_le hLD
  have hlog' : 1+Real.log (2*(L:ℝ)^2*(A*B:ℕ)^2) ≤ 9005*z := calc
    _ ≤ 1+Real.log (x^5) := by
      gcongr
      calc
        _ ≤ x*x^2*x^2 := by
          have hL' : (L:ℝ) ≤ x := Nat.cast_le.mpr hLX
          have hD' : ((A*B:ℕ):ℝ) ≤ x := Nat.cast_le.mpr hDx
          gcongr
        _ = _ := by ring
    _ = 1+5*Real.log x := by rw [Real.log_pow]; norm_num
    _ ≤ _ := by linarith
  have hfrac : 1/(L:ℝ) ≤ 2/(x^(1/120:ℝ)) := by
    apply (div_le_div_iff₀ (by exact_mod_cast hL) (Real.rpow_pos_of_pos hx0 _)).mpr
    simpa only [one_mul] using hfloor
  have hpow : z^6*x/(x^(1/120:ℝ)) = x^(199/200:ℝ) := by
    dsimp [z]
    rw [←Real.rpow_mul_natCast hx0.le,←Real.rpow_add_one hx0.ne',
      ←Real.rpow_sub hx0]
    norm_num
  apply hb.trans
  calc
    _ = (J*z)*((1801*J)*z^2)^2*(144*((V:ℝ)*T))*(1+Real.log (2*(L:ℝ)^2*(A*B:ℕ)^2))*(1/(L:ℝ)) := by ring
    _ ≤ (J*z)*((1801*J)*z^2)^2*(144*(4*x))*(9005*z)*(2/x^(1/120:ℝ)) := by
      apply mul_le_mul _ hfrac (by positivity) (by positivity)
      apply mul_le_mul _ hlog' _ (by positivity)
      · gcongr
      · have harg : (1:ℝ) ≤ 2*(L:ℝ)^2*(A*B:ℕ)^2 := by
          exact_mod_cast (show 1≤2*L^2*(A*B)^2 from Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hL _)) (pow_pos hDpos _))
        linarith [Real.log_nonneg harg]
    _ = C*(z^6*x/(x^(1/120:ℝ))) := by dsimp only [C]; ring
    _ = _ := by rw [hpow]

def centralBand (m X : ℕ) [NeZero m] : Finset (ZMod m) := univ.filter fun b =>
  ∃ (a : ℤ) (q : ℕ), IsCoprime a (q:ℤ) ∧ DyadicScale X (1/3) q ∧
    |(b.val:ℝ)/m-(a:ℝ)/q| ≤ 1/(q:ℝ)^2

/-- A weighted Type II block in the Fourier transform of the shifted sieve. -/
def modulusSum (V T : ℕ) (P : Finset (ℕ × ℕ)) (r : ℕ → ℕ) (w : ℕ × ℕ → ℂ)
    (f g : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ p ∈ P, w p * dyadicBilinear V T (p.1*p.2) (r (p.1*p.2)) f g θ

/-- The resulting convolution exceptional set is uniform in the signs of the
factored sieve weight and in the test function of bounded square mass. -/
theorem central_typeII_convolution :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in Filter.atTop, ∀ A B V T : ℕ,
      DyadicScale X (2/5) (A*B) → DyadicScale X (1/2) V → DyadicScale X (1/2) T →
      ∀ P : Finset (ℕ × ℕ), P ⊆ Ioc (A/2) A ×ˢ Ioc (B/2) B →
      ∀ r : ℕ → ℕ, (∀ p ∈ P, (r (p.1*p.2)).Coprime (p.1*p.2)) →
      ∀ w : ℕ × ℕ → ℂ, (∀ p ∈ P, ‖w p‖ ≤ 1) →
      ∀ f g : ℕ → ℂ, SieveCoefficient f → SieveCoefficient g →
      ∀ (m : ℕ) [NeZero m], ∀ h : ZMod m → ℂ, (∑ k : ZMod m, ‖h k‖^2) ≤ X →
      ∀ η : ℝ, 0<η →
      let F := fun b : ZMod m => modulusSum V T P r w f g ((b.val:ℝ)/m)
      (((univ : Finset (ZMod m)).filter (fun n => η*X < ‖PrimeFourier.band (centralBand m X) F h n‖)).card:ℝ)
        ≤ C*(X:ℝ)^(99/100:ℝ)/η^2 := by
  obtain ⟨C,hC,hsum⟩ := central_typeII_average
  refine ⟨C^2,sq_pos_of_pos hC,?_⟩
  filter_upwards [hsum,Filter.eventually_ge_atTop (1:ℕ)] with X hX h1
  intro A B V T hD hV hT P hP r hu w hw f g hf hg m _ h hh η hη
  let F := fun b : ZMod m => modulusSum V T P r w f g ((b.val:ℝ)/m)
  let E := (univ : Finset (ZMod m)).filter (fun n => η*X < ‖PrimeFourier.band (centralBand m X) F h n‖)
  have hx : 0<(X:ℝ) := by exact_mod_cast h1
  have hb (b : ZMod m) (hb : b ∈ centralBand m X) : ‖F b‖ ≤ C*(X:ℝ)^(199/200:ℝ) := by
    obtain ⟨a,q,hc,hq,ha⟩ := (mem_filter.mp hb).2
    apply (norm_sum_le ..).trans
    apply le_trans _ (hX A B q V T hD hq hV hT _ a hc ha P hP r hu f g hf hg)
    exact sum_le_sum (fun p hp => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hw p hp))
  have hmass := (PrimeFourier.band_energy (centralBand m X) F h hb).trans
    (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  have he : (E.card:ℝ)*(η*X)^2 ≤ ∑ n : ZMod m, ‖PrimeFourier.band (centralBand m X) F h n‖^2 := calc
    _ = ∑ _n ∈ E, (η*X)^2 := by simp
    _ ≤ ∑ n ∈ E, ‖PrimeFourier.band (centralBand m X) F h n‖^2 := sum_le_sum (fun n hn =>
      pow_le_pow_left₀ (mul_nonneg hη.le hx.le) (mem_filter.mp hn).2.le 2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun n _ _ => sq_nonneg _)
  have hp : (C*(X:ℝ)^(199/200:ℝ))^2*X = (C^2*(X:ℝ)^(99/100:ℝ))*(X:ℝ)^2 := by
    rw [mul_pow,mul_assoc,←Real.rpow_mul_natCast hx.le,←Real.rpow_add_one hx.ne',mul_assoc,
      ←Real.rpow_add_natCast hx.ne']
    norm_num
  have hle := (he.trans hmass).trans_eq hp
  change (E.card:ℝ) ≤ _
  apply (le_div_iff₀ (sq_pos_of_pos hη)).mpr
  apply le_of_mul_le_mul_right (a:=(X:ℝ)^2) _ (sq_pos_of_pos hx)
  simpa only [mul_pow,mul_assoc] using hle


/-- Frequencies admitting a reduced approximant in the full range of the
two-sided minor-arc bound for a box of area N. -/
def minorDenominatorBand (m N L : ℕ) [NeZero m] : Finset (ZMod m) := univ.filter fun b =>
  ∃ (a : ℤ) (q : ℕ), IsCoprime a (q:ℤ) ∧ L^16 ≤ q ∧ 2*q*L^16 ≤ N ∧
    |(b.val:ℝ)/m-(a:ℝ)/q| ≤ 1/(q:ℝ)^2

/-- After averaging over the two modulus factors, the full minor band has a
power-saving convolution exceptional set as soon as the coefficient and
divisor losses are smaller than L. -/
theorem factored_minor_convolution (A B L V T : ℕ) (hL : 0<L) (hD : L^7≤A*B)
    (hV : L^2*(A*B)≤V) (hT : L^2*(A*B)≤T) (harea : L^18*(A*B)^2≤V*T)
    (P : Finset (ℕ × ℕ)) (hP : P ⊆ Ioc (A/2) A ×ˢ Ioc (B/2) B)
    (r : ℕ → ℕ) (hu : ∀ p ∈ P, (r (p.1*p.2)).Coprime (p.1*p.2))
    (w : ℕ × ℕ → ℂ) (hw : ∀ p ∈ P, ‖w p‖ ≤ 1)
    (f g : ℕ → ℂ) (W J : ℝ) (hW : 0<W) (hJ : 0≤J)
    (hf : ∀ v ∈ Ioc (V/2) V, ‖f v‖ ≤ W) (hg : ∀ n ∈ Ioc (T/2) T, ‖g n‖ ≤ W)
    (hmult : ∀ p ∈ P, ((p.1*p.2).divisors.card:ℝ) ≤ J)
    (m : ℕ) [NeZero m] (h : ZMod m → ℂ) (hh : (∑ k : ZMod m, ‖h k‖^2) ≤ (V*T:ℕ))
    (η : ℝ) (hη : 0<η) :
    let N := V*T
    let S := minorDenominatorBand m N L
    let F := fun b : ZMod m => modulusSum V T P r w f g ((b.val:ℝ)/m)
    (((univ : Finset (ZMod m)).filter (fun n => η*N < ‖PrimeFourier.band S F h n‖)).card:ℝ)
      ≤ (144*J*W^2*(1+Real.log (2*(N:ℝ)))/L)^2*N/η^2 := by
  let N := V*T
  let S := minorDenominatorBand m N L
  let F := fun b : ZMod m => modulusSum V T P r w f g ((b.val:ℝ)/m)
  let K := 144*J*W^2*(1+Real.log (2*(N:ℝ)))/L
  let E := (univ : Finset (ZMod m)).filter (fun n => η*N < ‖PrimeFourier.band S F h n‖)
  have hN : 0<(N:ℝ) := by
    exact_mod_cast (Nat.mul_pos (pow_pos hL 18) (pow_pos ((pow_pos hL 7).trans_le hD) 2)).trans_le harea
  have hb (b : ZMod m) (hbs : b ∈ S) : ‖F b‖ ≤ K*N := by
    obtain ⟨a,q,hc,hl,hr,ha⟩ := (mem_filter.mp hbs).2
    apply (norm_sum_le ..).trans
    have hd := factored_all_minor_denominators _ a q hc ha A B L V T hL hD hl hr hV hT harea
      P hP r hu f g W J hW hJ hf hg hmult
    apply le_trans (sum_le_sum (fun p hp => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw p hp))) (hd.trans _)
    dsimp only [K,N]
    push_cast
    apply le_of_eq
    ring
  have hmass := (PrimeFourier.band_energy S F h hb).trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  have he : (E.card:ℝ)*(η*N)^2 ≤ ∑ n : ZMod m, ‖PrimeFourier.band S F h n‖^2 := calc
    _ = ∑ _n ∈ E, (η*N)^2 := by simp
    _ ≤ ∑ n ∈ E, ‖PrimeFourier.band S F h n‖^2 := sum_le_sum (fun n hn =>
      pow_le_pow_left₀ (mul_nonneg hη.le hN.le) (mem_filter.mp hn).2.le 2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun n _ _ => sq_nonneg _)
  change (E.card:ℝ) ≤ K^2*N/η^2
  apply (le_div_iff₀ (sq_pos_of_pos hη)).mpr
  apply le_of_mul_le_mul_right (a:=(N:ℝ)^2) _ (sq_pos_of_pos hN)
  calc (E.card:ℝ)*η^2*(N:ℝ)^2 = (E.card:ℝ)*(η*N)^2 := by ring
       _ ≤ (K*N)^2*N := he.trans hmass
       _ = _ := by ring

private theorem single_progression_phase (T d : ℕ) (hd : 0<d) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ u, P u → ∀ v, P v ↔ Nat.ModEq d v u) (θ : ℝ) :
    ‖∑ m ∈ (Ioc (T/2) T).filter P, HyperbolaCorrelation.phase (θ*m)‖ ≤
      VaughanBilinear.geometricBound (T/d+1) (θ*d) := by
  let E := (Ioc (T/2) T).filter P
  by_cases he : E.Nonempty
  · let u := E.min' he
    have hu : u∈E := min'_mem E he
    obtain ⟨hut,hup⟩ := mem_filter.mp hu
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hut
    let K := (T-u)/d+1
    have hset : E=(range K).image (fun j => u+d*j) := by
      ext v
      constructor
      · intro hv
        have huv : u≤v := min'_le _ _ hv
        obtain ⟨hvt,hvp⟩ := mem_filter.mp hv
        obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add huv).mp ((hP _ hup _).mp hvp).symm
        refine mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr ?_)),hj.symm⟩
        have hvT := (mem_Ioc.mp hvt).2
        rw [mul_comm]
        omega
      · intro hv
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
        have hmul := (Nat.le_div_iff_mul_le hd).mp (Nat.le_of_lt_succ (mem_range.mp hj))
        rw [mul_comm j d] at hmul
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,(hP _ hup _).mpr (Nat.add_mul_mod_self_left u d j)⟩
    have hinj : Function.Injective (fun j : ℕ => u+d*j) := fun _ _ hx =>
      Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hx)
    change ‖∑ m ∈ E, _‖ ≤ _
    rw [hset,sum_image hinj.injOn]
    have hsplit (j : ℕ) : HyperbolaCorrelation.phase (θ*((u+d*j:ℕ):ℝ)) =
        HyperbolaCorrelation.phase (θ*u)*VaughanBilinear.phase (θ*d*j) := by
      rw [←HyperbolaCorrelation.phase_eq_vaughan,←HyperbolaCorrelation.phase_add]
      congr 1
      push_cast
      ring
    simp_rw [hsplit]
    rw [←mul_sum,norm_mul,HyperbolaCorrelation.norm_phase,one_mul]
    exact (VaughanBilinear.phase_sum_le_geometricBound _ _).trans
      (HyperbolaCorrelation.geometricBound_mono (Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le ..))) _)
  · change ‖∑ m ∈ E, _‖ ≤ _
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty,norm_zero]
    exact (norm_nonneg _).trans (VaughanBilinear.phase_sum_le_geometricBound _ _)

private def congruenceColumn (θ : ℝ) (c r s m n : ℕ) : ℂ :=
  if Nat.ModEq (r*s) (m*n) c then HyperbolaCorrelation.phase (θ*m*n) else 0

/-- Geometric majorant for a pair of columns after keeping the common factor
r outside Cauchy--Schwarz. Both the shorter congruence and the period of the
long variable enter before taking absolute values. -/
def dispersionCost (T r s t n k : ℕ) (θ : ℝ) : ℝ :=
  if Nat.ModEq (r*(s.gcd t)) n k then
    truncatedInv ((T/(r*(s.lcm t))+1:ℕ):ℝ)
      (intDistance (θ*(r^2*s*t:ℕ)*((n-k+(k-n))/(r*(s.gcd t)):ℕ))) else 0

private theorem dispersionCost_swap (T r s t n k : ℕ) (θ : ℝ) :
    dispersionCost T r s t n k θ = dispersionCost T r t s k n θ := by
  dsimp only [dispersionCost]
  rw [Nat.gcd_comm t s,Nat.lcm_comm t s,show r^2*t*s=r^2*s*t by ring,
    Nat.add_comm (k-n) (n-k)]
  by_cases h : Nat.ModEq (r*s.gcd t) n k
  · simp [h,h.symm]
  · simp [h,show ¬Nat.ModEq (r*s.gcd t) k n from fun h' => h h'.symm]

private theorem dispersion_cost_nonneg (T r s t n k : ℕ) (θ : ℝ) :
    0≤dispersionCost T r s t n k θ := by
  unfold dispersionCost
  split_ifs
  · exact truncatedInv_nonneg (Nat.cast_nonneg _) (intDistance_nonneg _)
  · rfl

private theorem dispersion_ordered_column (T r s t n k c : ℕ) (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (hcs : c.Coprime (r*s)) (hct : c.Coprime (r*t)) (hk : k≤n) (θ : ℝ) :
    ‖∑ m ∈ Ioc (T/2) T, congruenceColumn θ c r s m n * conj (congruenceColumn θ c r t m k)‖
      ≤ dispersionCost T r s t n k θ := by
  let D := r*(s.lcm t)
  let G := r*(s.gcd t)
  have hD : 0<D := Nat.mul_pos hr (Nat.lcm_pos hs ht)
  have hG : 0<G := Nat.mul_pos hr (Nat.gcd_pos_of_pos_left _ hs)
  let P := fun m => Nat.ModEq (r*s) (m*n) c ∧ Nat.ModEq (r*t) (m*k) c
  let E := (Ioc (T/2) T).filter P
  let x := θ*((n:ℝ)-k)
  have heq : (∑ m ∈ Ioc (T/2) T, congruenceColumn θ c r s m n * conj (congruenceColumn θ c r t m k)) =
      ∑ m ∈ E, HyperbolaCorrelation.phase (x*m) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro m _
    by_cases hn : Nat.ModEq (r*s) (m*n) c <;> by_cases hk' : Nat.ModEq (r*t) (m*k) c <;>
      simp [congruenceColumn,hn,hk',←HyperbolaCorrelation.phase_sub]
    congr 1
    dsimp only [x]
    ring
  rw [heq]
  by_cases he : E.Nonempty
  · obtain ⟨u,hu⟩ := he
    obtain ⟨hun,huk⟩ := (mem_filter.mp hu).2
    have hgs : G∣r*s := Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left ..)
    have hgt : G∣r*t := Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right ..)
    have huG : u.Coprime G := (Nat.coprime_mul_iff_left.mp
      (hun.gcd_eq.trans hcs : (u*n).Coprime (r*s))).1.of_dvd_right hgs
    have hnk := Nat.ModEq.cancel_left_of_coprime huG.symm
      ((hun.of_dvd hgs).trans (huk.of_dvd hgt).symm)
    have hperiod (a : ℕ) (ha : P a) (v : ℕ) : P v ↔ Nat.ModEq D v a := by
      have hunit (n c d a : ℕ) (hu : c.Coprime d) (hz : Nat.ModEq d (a*n) c) :
          Nat.ModEq d (v*n) c ↔ Nat.ModEq d v a := by
        have hn : n.Coprime d := (Nat.coprime_mul_iff_left.mp (hz.gcd_eq.trans hu : (a*n).Coprime d)).2
        exact ⟨fun h => Nat.ModEq.cancel_right_of_coprime hn.symm (h.trans hz.symm),
          fun h => (h.mul_right n).trans hz⟩
      dsimp only [P,D]
      rw [hunit n c (r*s) a hcs ha.1,hunit k c (r*t) a hct ha.2,Nat.modEq_and_modEq_iff_modEq_lcm,Nat.lcm_mul_left]
    have hz : (n-k)/G*G=n-k := Nat.div_mul_cancel hnk.symm.dvd'
    have hfreq : x*D=θ*(r^2*s*t:ℕ)*((n-k)/G:ℕ) := by
      have hm : (n-k)*D=(r^2*s*t)*((n-k)/G) := calc
        _ = ((n-k)/G)*(G*D) := by rw [←Nat.mul_assoc ((n-k)/G) G D,hz]
        _ = _ := by dsimp [G,D]; rw [show r*s.gcd t*(r*s.lcm t)=r^2*(s.gcd t*s.lcm t) by ring,Nat.gcd_mul_lcm]; ring
      have hcast : ((n:ℝ)-k)*D=((r^2*s*t:ℕ):ℝ)*((n-k)/G:ℕ) := by
        simpa only [Nat.cast_mul,Nat.cast_sub hk] using congrArg (fun y : ℕ => (y:ℝ)) hm
      dsimp only [x]
      rw [mul_assoc,hcast,←mul_assoc]
    unfold dispersionCost
    rw [ite_eq_left (show Nat.ModEq (r*s.gcd t) n k from hnk)]
    simp only [Nat.sub_eq_zero_of_le hk,Nat.add_zero]
    exact (single_progression_phase T D hD P hperiod x).trans ((VaughanBilinear.geometricBound_le_truncatedInv _ _).trans_eq (by rw [hfreq]))
  · rw [not_nonempty_iff_eq_empty.mp he,sum_empty,norm_zero]
    exact dispersion_cost_nonneg ..

private theorem factored_column_dispersion (T r s t n k c : ℕ) (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (hcs : c.Coprime (r*s)) (hct : c.Coprime (r*t)) (θ : ℝ) :
    ‖∑ m ∈ Ioc (T/2) T, congruenceColumn θ c r s m n * conj (congruenceColumn θ c r t m k)‖
      ≤ dispersionCost T r s t n k θ := by
  rcases le_total k n with h | h
  · exact dispersion_ordered_column T r s t n k c hr hs ht hcs hct h θ
  · rw [dispersionCost_swap,←VaughanBilinear.correlation_norm_symm (Ioc (T/2) T)
      (fun m (p : ℕ × ℕ) => congruenceColumn θ c r p.1 m p.2) (t,k) (s,n)]
    exact dispersion_ordered_column T r t s k n c hr ht hs hct hcs h θ

/-- The modulus factor r is kept outside the Cauchy step. This gives the
dispersion sum over pairs of short factors and short variables, even when
the product modulus exceeds the length of the short variable. -/
theorem factored_dispersion_energy (T V c : ℕ) (θ : ℝ) (R : Finset ℕ) (S : ℕ → Finset ℕ)
    (hr : ∀ r ∈ R, 0<r) (hs : ∀ r ∈ R, ∀ s ∈ S r, 0<s ∧ c.Coprime (r*s))
    (f g : ℕ → ℂ) (hf : ∀ m ∈ Ioc (T/2) T, ‖f m‖≤1) (hg : ∀ n ∈ Ioc (V/2) V, ‖g n‖≤1) :
    (∑ r ∈ R, ∑ s ∈ S r, ‖dyadicBilinear T V (r*s) c f g θ‖)^2 ≤
      (R.card:ℝ)*T* ∑ r ∈ R, ∑ p ∈ S r ×ˢ Ioc (V/2) V, ∑ j ∈ S r ×ˢ Ioc (V/2) V,
        dispersionCost T r p.1 j.1 p.2 j.2 θ := by
  let B := fun r s => dyadicBilinear T V (r*s) c f g θ
  let H := fun r => ∑ s ∈ S r, ‖B r s‖
  let E := fun r => ∑ p ∈ S r ×ˢ Ioc (V/2) V, ∑ j ∈ S r ×ˢ Ioc (V/2) V,
    dispersionCost T r p.1 j.1 p.2 j.2 θ
  have hmass : (∑ m ∈ Ioc (T/2) T, ‖f m‖^2) ≤ (T:ℝ) := calc
    _ ≤ ∑ _m ∈ Ioc (T/2) T, (1:ℝ) := sum_le_sum fun m hm => by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hf m hm) 2
    _ ≤ _ := by simp [Nat.card_Ioc]
  have hrow (r : ℕ) (hR : r ∈ R) : (H r)^2 ≤ (T:ℝ)*E r := by
    let z := fun s => (‖B r s‖:ℂ)/(B r s)
    let Z := fun m (p : ℕ × ℕ) => congruenceColumn θ c r p.1 m p.2
    let b := fun (p : ℕ × ℕ) => z p.1*g p.2
    have hz (s : ℕ) : ‖z s‖≤1 := by
      dsimp [z]
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact div_self_le_one _
    have hphase (s : ℕ) : z s*B r s=(‖B r s‖:ℂ) := by
      by_cases h : B r s=0 <;> simp [z,h]
    have he : (H r:ℂ) = ∑ m ∈ Ioc (T/2) T, f m* ∑ p ∈ S r ×ˢ Ioc (V/2) V, b p*Z m p := by
      have hb (s : ℕ) : z s*B r s=∑ m ∈ Ioc (T/2) T, ∑ n ∈ Ioc (V/2) V, f m*(b (s,n)*Z m (s,n)) := by
        unfold B dyadicBilinear
        rw [mul_sum]
        apply sum_congr rfl
        intro m _
        rw [mul_sum]
        apply sum_congr rfl
        intro n _
        by_cases h : Nat.ModEq (r*s) (m*n) c <;> simp [Z,b,congruenceColumn,h]; ring
      calc (H r:ℂ) = ∑ s ∈ S r, z s*B r s := by simp [H,hphase]
           _ = ∑ s ∈ S r, ∑ m ∈ Ioc (T/2) T, ∑ n ∈ Ioc (V/2) V, f m*(b (s,n)*Z m (s,n)) := sum_congr rfl fun s _ => hb s
           _ = _ := by rw [sum_comm]; simp only [sum_product,mul_sum]
    have hen := VaughanBilinear.norm_bilinear_sq_le (Ioc (T/2) T) (S r ×ˢ Ioc (V/2) V) f b Z
    rw [←he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun s _ => norm_nonneg _)] at hen
    apply hen.trans
    apply mul_le_mul hmass _ (sum_nonneg fun p _ => sum_nonneg fun j _ => by positivity) (Nat.cast_nonneg _)
    apply sum_le_sum
    intro p hp
    apply sum_le_sum
    intro j hj
    obtain ⟨hps,hpn⟩ := mem_product.mp hp
    obtain ⟨hjs,hjn⟩ := mem_product.mp hj
    have hb' (p : ℕ × ℕ) (hp : p.2∈Ioc (V/2) V) : ‖b p‖≤1 := by
      rw [show b p=z p.1*g p.2 from rfl,norm_mul]
      exact (mul_le_mul (hz _) (hg _ hp) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hpj : ‖b p‖*‖b j‖≤1 :=
      (mul_le_mul (hb' _ hpn) (hb' _ hjn) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    apply (mul_le_of_le_one_left (norm_nonneg _) hpj).trans
    exact factored_column_dispersion T r p.1 j.1 p.2 j.2 c (hr _ hR)
      (hs _ hR _ hps).1 (hs _ hR _ hjs).1 (hs _ hR _ hps).2 (hs _ hR _ hjs).2 θ
  have hcs := sum_mul_sq_le_sq_mul_sq R (fun _ => (1:ℝ)) H
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  change (∑ r ∈ R,H r)^2 ≤ (R.card:ℝ)*T* ∑ r ∈ R,E r
  apply hcs.trans
  rw [mul_assoc,Finset.mul_sum R (fun r => E r) (T:ℝ)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum hrow) (Nat.cast_nonneg _)

private theorem truncated_cap_mono {U W : ℝ} (hu : U≤W) (x : ℝ) :
    truncatedInv U x ≤ truncatedInv W x := by
  unfold truncatedInv
  split_ifs
  · exact hu
  · exact min_le_min_right _ hu

private theorem gcd_class_count (S : Finset ℕ) (B s g : ℕ) (hS : S ⊆ Icc 1 B) :
    (S.filter (fun t => s.gcd t=g)).card ≤ B/g := by
  rw [←Nat.card_multiples' B g]
  apply card_le_card
  intro t ht
  obtain ⟨ht,hg⟩ := mem_filter.mp ht
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hS ht)
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hg ▸ Nat.gcd_dvd_right s t⟩

private theorem gcd_sums (B s G : ℕ) (hs : 0<s) (S : Finset ℕ) (hS : S ⊆ Icc 1 B) :
    (∑ t ∈ S, s.gcd t) ≤ s.divisors.card*B ∧
    (S.filter (fun t => G<s.gcd t)).card*G ≤ s.divisors.card*B := by
  have hm (t : ℕ) (_ : t ∈ S) : s.gcd t∈s.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hs.ne'⟩
  constructor
  · rw [←sum_fiberwise_of_maps_to hm (fun t => s.gcd t)]
    calc _ ≤ ∑ _g ∈ s.divisors, B := by
           apply sum_le_sum
           intro g _
           have he : (∑ t ∈ S.filter (fun t => s.gcd t=g), s.gcd t) =
               (S.filter (fun t => s.gcd t=g)).card*g := by
             rw [sum_congr rfl (fun t ht => (mem_filter.mp ht).2)]; simp
           rw [he]
           exact (Nat.mul_le_mul_right g (gcd_class_count S B s g hS)).trans (Nat.div_mul_le_self B g)
         _ = _ := by simp
  · let Y := S.filter (fun t => G<s.gcd t)
    have hmap (t : ℕ) (ht : t ∈ Y) : s.gcd t∈s.divisors := hm t (mem_filter.mp ht).1
    calc Y.card*G = ∑ t ∈ Y, G := by simp
         _ = ∑ g ∈ s.divisors, ∑ _t ∈ Y.filter (fun t => s.gcd t=g), G := (sum_fiberwise_of_maps_to hmap _).symm
         _ ≤ ∑ _g ∈ s.divisors, B := by
           apply sum_le_sum
           intro g _
           by_cases hg : G<g
           · simp only [sum_const,nsmul_eq_mul]
             exact (Nat.mul_le_mul (gcd_class_count Y B s g ((filter_subset ..).trans hS)) hg.le).trans (Nat.div_mul_le_self B g)
           · have he : Y.filter (fun t => s.gcd t=g)=∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
               obtain ⟨hy,h⟩ := mem_filter.mp ht
               exact hg (h ▸ (mem_filter.mp hy).2)
             simp [he]
         _ = _ := by simp

private theorem indexed_divisor_sum (B V r K : ℕ) (hr : 0<r) (S : Finset ℕ) (hS : S⊆Icc 1 B)
    (hK : B^2*(V/r)≤K) (F : ℕ → ℝ) (hF : ∀ j, 0≤F j) (J : ℕ)
    (hJ : ∀ j ∈ Icc 1 K, j.divisors.card≤J) :
    (∑ s ∈ S, ∑ t ∈ S, ∑ h ∈ Icc 1 (V/(r*(s.gcd t))), F (s*t*h)) ≤
      (J:ℝ)^2 * ∑ j ∈ Icc 1 K, F j := by
  let U := (S ×ˢ S).sigma (fun p => Icc 1 (V/(r*(p.1.gcd p.2))))
  let A := (Icc 1 K).sigma (fun j => j.divisors ×ˢ j.divisors)
  let idx := fun (u : (p : ℕ × ℕ) × ℕ) =>
    (⟨u.1.1*u.1.2*u.2, u.1⟩ : (j : ℕ) × (ℕ × ℕ))
  have hmap (u : (p : ℕ × ℕ) × ℕ) (hu : u∈U) : idx u ∈ A := by
    obtain ⟨⟨s,t⟩,h⟩ := u
    obtain ⟨hst,hh⟩ := mem_sigma.mp hu
    obtain ⟨hs,ht⟩ := mem_product.mp hst
    obtain ⟨hs₁,hs₂⟩ := mem_Icc.mp (hS hs)
    obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp (hS ht)
    obtain ⟨hh₁,hh₂⟩ := mem_Icc.mp hh
    have hj : 0<s*t*h := Nat.mul_pos (Nat.mul_pos hs₁ ht₁) hh₁
    have hle : h≤V/r := hh₂.trans (Nat.div_le_div_left
      (Nat.le_mul_of_pos_right r (Nat.gcd_pos_of_pos_left _ hs₁)) hr)
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hj,(Nat.mul_le_mul ((Nat.mul_le_mul hs₂ ht₂).trans_eq (pow_two B).symm) hle).trans hK⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_right s t) h,hj.ne'⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_left t s) h,hj.ne'⟩⟩⟩
  have hinj : Set.InjOn idx U := by
    rintro ⟨⟨s,t⟩,h⟩ hu ⟨⟨s',t'⟩,h'⟩ hv eq
    have ep : (s,t)=(s',t') := congrArg Sigma.snd eq
    cases ep
    have ej : s*t*h=s*t*h' := congrArg Sigma.fst eq
    obtain ⟨hs,ht⟩ := mem_product.mp (mem_sigma.mp hu).1
    have ep' := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (mem_Icc.mp (hS hs)).1 (mem_Icc.mp (hS ht)).1) ej
    subst h'
    rfl
  have hsum := sum_le_sum_of_injOn (s:=U) (t:=A) (f:= fun u => F (idx u).1) (g:=fun z => F z.1) idx hinj
    (image_subset_iff.mpr hmap) (fun _ _ => le_rfl) (fun z _ _ => hF z.1)
  calc _ = ∑ u ∈ U, F (idx u).1 := by simp only [U,idx,sum_sigma,sum_product]
       _ ≤ ∑ z ∈ A,F z.1 := hsum
       _ ≤ _ := by
         simp only [A,sum_sigma,mul_sum]
         apply sum_le_sum
         intro j hj
         simp only [sum_const,card_product,nsmul_eq_mul,Nat.cast_mul]
         apply mul_le_mul_of_nonneg_right _ (hF j)
         rw [pow_two]
         gcongr <;> exact_mod_cast hJ j hj

private def dispersionFrequency (θ : ℝ) (r : ℕ) (H : ℝ) (j : ℕ) : ℝ :=
  truncatedInv H (intDistance (θ*(r:ℝ)^2*j))

private theorem dispersion_neighbors (T V r s t n : ℕ) (hr : 0<r) (hs : 0<s) (hn : n≤V) (θ : ℝ)
    (W : ℝ) (hW : ((T/(r*s.lcm t)+1:ℕ):ℝ)≤W) :
    (∑ k ∈ Ioc (V/2) V, dispersionCost T r s t n k θ) ≤ ((T/(r*s.lcm t)+1:ℕ):ℝ)+
      2*∑ h ∈ Icc 1 (V/(r*s.gcd t)), dispersionFrequency θ r W (s*t*h) := by
  let D := r*s.gcd t
  let S := Ioc (V/2) V
  let U := S.filter (fun k => k≠n ∧ Nat.ModEq D n k)
  let idx := fun k : ℕ => ((n-k+(k-n))/D,decide (k<n))
  let A := Icc 1 (V/D) ×ˢ (univ : Finset Bool)
  let F := fun h => dispersionFrequency θ r W (s*t*h)
  have hd := Nat.mul_pos hr (Nat.gcd_pos_of_pos_left t hs)
  have hd' : 0<D := hd
  have hW0 := (Nat.cast_nonneg (α:=ℝ) _).trans hW
  have hF (h : ℕ) : 0≤F h := truncatedInv_nonneg hW0 (intDistance_nonneg _)
  have hrecover (k : ℕ) (hk : k ∈ U) : (idx k).1*D=n-k+(k-n) := by
    obtain ⟨hkn,hc⟩ := (mem_filter.mp hk).2
    apply Nat.div_mul_cancel
    rcases le_total k n with h | h
    · simpa [Nat.sub_eq_zero_of_le h] using hc.symm.dvd'
    · simpa [Nat.sub_eq_zero_of_le h] using hc.dvd'
  have hmap (k : ℕ) (hk : k ∈ U) : idx k ∈ A := by
    obtain ⟨hS,hne,_⟩ := mem_filter.mp hk
    have hkV := (mem_Ioc.mp hS).2
    have he := hrecover k hk
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hd').mpr ?_⟩,mem_univ _⟩
    · by_contra! hz
      have hzero : (idx k).1=0 := by omega
      rw [hzero,zero_mul] at he
      omega
    · omega
  have hinj : Set.InjOn idx U := by
    intro k hk j hj he
    have h₁ := hrecover k hk
    have h₂ := hrecover j hj
    have heq := congrArg Prod.fst he
    rw [heq] at h₁
    have hdirec : (k<n) ↔ (j<n) := by simpa [idx] using congrArg Prod.snd he
    omega
  have hpoint (k : ℕ) (hk : k∈U) : dispersionCost T r s t n k θ ≤ F (idx k).1 := by
    have h := (mem_filter.mp hk).2.2
    unfold dispersionCost
    rw [ite_eq_left (show Nat.ModEq (r*s.gcd t) n k from h)]
    let j := (n-k+(k-n))/D
    have hf : θ*((r^2*s*t:ℕ):ℝ)*j=θ*(r:ℝ)^2*((s*t*j:ℕ):ℝ) := by
      push_cast
      ring
    change truncatedInv _ (intDistance (θ*((r^2*s*t:ℕ):ℝ)*j)) ≤
      truncatedInv W (intDistance (θ*(r:ℝ)^2*((s*t*j:ℕ):ℝ)))
    rw [hf]
    exact truncated_cap_mono hW _
  have hsum : (∑ k ∈ U, dispersionCost T r s t n k θ) ≤ ∑ p ∈ A,F p.1 := calc
    _ ≤ ∑ k ∈ U,F (idx k).1 := sum_le_sum hpoint
    _ = ∑ p ∈ U.image idx,F p.1 := by rw [sum_image hinj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmap) (fun p _ _ => hF p.1)
  have hdiag : dispersionCost T r s t n n θ ≤ ((T/(r*s.lcm t)+1:ℕ):ℝ) := by
    unfold dispersionCost
    simp only [Nat.ModEq.refl,ite_true]
    exact truncatedInv_le_cap ..
  calc _ ≤ ∑ k ∈ insert n U, dispersionCost T r s t n k θ := by
         have hfilt : (∑ k ∈ S, dispersionCost T r s t n k θ) =
             ∑ k ∈ S.filter (fun k => k=n ∨ Nat.ModEq D n k), dispersionCost T r s t n k θ := by
           rw [sum_filter]
           apply sum_congr rfl
           intro k _
           by_cases h : k=n ∨ Nat.ModEq D n k
           · simp [h]
           · simp [h,dispersionCost,show ¬Nat.ModEq (r*s.gcd t) n k from (not_or.mp h).2]
         rw [hfilt]
         apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => dispersion_cost_nonneg ..)
         intro k hk
         obtain ⟨hS,h⟩ := mem_filter.mp hk
         rcases eq_or_ne k n with hkn | hkn
         · simp [hkn]
         · exact mem_insert_of_mem (mem_filter.mpr ⟨hS,hkn,h.resolve_left hkn⟩)
       _ = dispersionCost T r s t n n θ + ∑ k ∈ U, dispersionCost T r s t n k θ :=
         sum_insert (fun hn => (mem_filter.mp hn).2.1 rfl)
       _ ≤ ((T/(r*s.lcm t)+1:ℕ):ℝ)+∑ p ∈ A,F p.1 := add_le_add hdiag hsum
       _ = _ := by simp [A,D,F,sum_product,two_mul,sum_add_distrib]

private theorem dispersion_row_split (T V r s t n G : ℕ) (hr : 0<r) (hs : 0<s) (hn : n≤V)
    (θ M : ℝ) (hM : 0≤M) (hc : ((T/(r*s.lcm t)+1:ℕ):ℝ)≤M*(s.gcd t)) :
    (∑ k ∈ Ioc (V/2) V, dispersionCost T r s t n k θ) ≤
      M*(s.gcd t)+(if G<s.gcd t then 2*((V/r:ℕ):ℝ)*M else 0)+
      2*∑ h ∈ Icc 1 (V/(r*s.gcd t)), dispersionFrequency θ r (M*G) (s*t*h) := by
  let g := s.gcd t
  by_cases h : G<g
  · rw [ite_eq_left (show G<s.gcd t from h)]
    have hb := dispersion_neighbors T V r s t n hr hs hn θ (M*g) hc
    have hsum : (∑ h ∈ Icc 1 (V/(r*g)), dispersionFrequency θ r (M*g) (s*t*h)) ≤ ((V/r:ℕ):ℝ)*M := calc
      _ ≤ ∑ _h ∈ Icc 1 (V/(r*g)), M*g := sum_le_sum (fun _ _ => truncatedInv_le_cap ..)
      _ = (((V/(r*g))*g:ℕ):ℝ)*M := by simp; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hM
        exact_mod_cast (by rw [←Nat.div_div_eq_div_mul]; exact Nat.div_mul_le_self .. : V/(r*g)*g≤V/r)
    have hn0 : 0≤∑ h ∈ Icc 1 (V/(r*g)), dispersionFrequency θ r (M*G) (s*t*h) :=
      sum_nonneg fun _ _ => truncatedInv_nonneg (mul_nonneg hM (Nat.cast_nonneg _)) (intDistance_nonneg _)
    dsimp [g] at hb hsum hn0
    linarith
  · rw [ite_eq_right (show ¬G<s.gcd t from h),add_zero]
    have hcap : ((T/(r*s.lcm t)+1:ℕ):ℝ)≤M*G := hc.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_not_gt h : g≤G)) hM)
    exact (dispersion_neighbors T V r s t n hr hs hn θ _ hcap).trans (add_le_add_left hc _)

/-- Fully counted dispersion pairs for a fixed outer modulus factor.
Large common divisors contribute through the reciprocal of the splitting
point G. Nonzero differences with small common divisor are grouped by the
single frequency index s t h, with multiplicity bounded by the divisor square. -/
private theorem unbalanced_dispersion_row (T V r B G K J : ℕ) (hr : 0<r) (hG : 0<G)
    (θ M : ℝ) (hM : 0≤M) (S : Finset ℕ) (hS : S⊆Icc 1 B)
    (hc : ∀ s ∈ S, ∀ t ∈ S, ((T/(r*s.lcm t)+1:ℕ):ℝ)≤M*(s.gcd t))
    (hK : B^2*(V/r)≤K) (hJ : ∀ j ∈ Icc 1 K, j.divisors.card≤J)
    (hJS : ∀ s ∈ S, s.divisors.card≤J) :
    (∑ p ∈ S ×ˢ Ioc (V/2) V, ∑ j ∈ S ×ˢ Ioc (V/2) V, dispersionCost T r p.1 j.1 p.2 j.2 θ) ≤
      V*(M*J*B^2+2*((V/r:ℕ):ℝ)*M*(J*B^2)/G+
        2*(J:ℝ)^2 * ∑ j ∈ Icc 1 K, dispersionFrequency θ r (M*G) j) := by
  let F := dispersionFrequency θ r (M*G)
  let Z := 2*((V/r:ℕ):ℝ)*M
  have hZ : 0≤Z := by dsimp only [Z]; positivity
  have hF (j : ℕ) : 0≤F j := truncatedInv_nonneg (mul_nonneg hM (Nat.cast_nonneg _)) (intDistance_nonneg _)
  have hGr : 0<(G:ℝ) := by exact_mod_cast hG
  have hcard : (S.card:ℝ)≤B := by exact_mod_cast ((card_le_card hS).trans_eq (by simp : (Icc 1 B).card=B))
  have hfixed (s : ℕ) (hs : s∈S) :
      (∑ t ∈ S, (M*(s.gcd t)+(if G<s.gcd t then Z else 0))) ≤ M*(J*B:ℕ)+Z*((J*B:ℕ):ℝ)/G := by
    obtain ⟨h₁,h₂⟩ := gcd_sums B s G (mem_Icc.mp (hS hs)).1 S hS
    have hcount : ((S.filter (fun t => G<s.gcd t)).card:ℝ)≤(J*B:ℕ)/G := by
      apply (le_div_iff₀ hGr).mpr
      exact_mod_cast h₂.trans (Nat.mul_le_mul_right B (hJS s hs))
    rw [sum_add_distrib,←mul_sum,←sum_filter,sum_const,nsmul_eq_mul]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ hM
      exact_mod_cast h₁.trans (Nat.mul_le_mul_right B (hJS s hs))
    · calc _ ≤ ((J*B:ℕ):ℝ)/G*Z := mul_le_mul_of_nonneg_right hcount hZ
           _ = _ := by ring
  have hplain : (∑ s ∈ S, ∑ t ∈ S, (M*(s.gcd t)+(if G<s.gcd t then Z else 0))) ≤
      M*J*B^2+Z*(J*B^2)/G := calc
    _ ≤ ∑ _s ∈ S, (M*(J*B:ℕ)+Z*((J*B:ℕ):ℝ)/G) := sum_le_sum hfixed
    _ = (S.card:ℝ)*(M*(J*B:ℕ)+Z*((J*B:ℕ):ℝ)/G) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ (B:ℝ)*(M*(J*B:ℕ)+Z*((J*B:ℕ):ℝ)/G) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by push_cast; ring
  have htrip := indexed_divisor_sum B V r K hr S hS hK F hF J hJ
  let Y := M*J*B^2+Z*(J*B^2)/G+2*(J:ℝ)^2*∑ j ∈ Icc 1 K,F j
  have hFsum : 0≤∑ j ∈ Icc 1 K,F j := sum_nonneg fun j _ => hF j
  have hY : 0≤Y := by dsimp only [Y]; positivity
  have hrow (n : ℕ) (hn : n ∈ Ioc (V/2) V) :
      (∑ s ∈ S, ∑ t ∈ S, ∑ k ∈ Ioc (V/2) V, dispersionCost T r s t n k θ) ≤ Y := by
    calc _ ≤ ∑ s ∈ S, ∑ t ∈ S, ((M*(s.gcd t)+(if G<s.gcd t then Z else 0))+
              2*∑ h ∈ Icc 1 (V/(r*s.gcd t)),F (s*t*h)) := by
           apply sum_le_sum
           intro s hs
           exact sum_le_sum (fun t ht => dispersion_row_split T V r s t n G hr (mem_Icc.mp (hS hs)).1
             (mem_Ioc.mp hn).2 θ M hM (hc s hs t ht))
         _ ≤ Y := by
           dsimp only [Y]
           have hb := add_le_add hplain (mul_le_mul_of_nonneg_left htrip (by norm_num : (0:ℝ)≤2))
           simpa only [sum_add_distrib,mul_sum,mul_assoc] using hb
  calc _ = ∑ n ∈ Ioc (V/2) V, ∑ s ∈ S, ∑ t ∈ S, ∑ k ∈ Ioc (V/2) V, dispersionCost T r s t n k θ := by
         simp only [sum_product]
         rw [sum_comm (s:=S) (t:=Ioc (V/2) V)]
       _ ≤ ∑ _n ∈ Ioc (V/2) V,Y := sum_le_sum hrow
       _ = (((Ioc (V/2) V).card:ℕ):ℝ)*Y := by simp
       _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show (Ioc (V/2) V).card≤V by simp)) hY

/-- Mean of the geometric costs in the common factor r. A rational
approximation to the original frequency controls how many of the squares
can have a small secondary denominator. -/
private theorem dispersion_frequency_average (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0<q)
    (hc : IsCoprime a (q:ℤ)) (ha : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2)
    (D Y Z K : ℕ) (hY : 0<Y) (hZ : 0<Z) (R : Finset ℕ) (hR : R ⊆ Icc 1 D)
    (H : ℝ) (hH : 0≤H) :
    (∑ r ∈ R,∑ j ∈ Icc 1 K, dispersionFrequency θ r H j) ≤
      D*(4*(K:ℝ)*H/Y+2*H+(8*(K:ℝ)+4*Z)*(1+Real.log (2*(Z:ℝ))))+
      (Y:ℝ)*Real.sqrt (D+2*Real.sqrt (squarePairCost (Y*D^2) q Z))*(K*H) := by
  obtain ⟨E,hsub,hcard,he⟩ := quadratic_minor_approximants θ a q hq hc ha D Y Z hZ R hR
  let W := 1+Real.log (2*(Z:ℝ))
  let C := 4*(K:ℝ)*H/Y+2*H+(8*(K:ℝ)+4*Z)*W
  have hY' : 0<(Y:ℝ) := by exact_mod_cast hY
  have hZ' : 1≤(Z:ℝ) := by exact_mod_cast hZ
  have hW : 0≤W := by dsimp only [W]; linarith [Real.log_nonneg (show (1:ℝ)≤2*Z by linarith)]
  have hC : 0≤C := by dsimp only [C]; positivity
  have hgood (r : ℕ) (hr : r∈R \ E) : (∑ j ∈ Icc 1 K, dispersionFrequency θ r H j)≤C := by
    obtain ⟨v,hvY,hvZ,hvc,hva⟩ := he r hr
    let F := fun n : ℤ => truncatedInv H (intDistance ((θ*(r:ℝ)^2)*n))
    have hmap : (Icc 1 K).image (fun j : ℕ => (j:ℤ))⊆Ico (1:ℤ) (1+K) := by
      intro n hn
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp hj
      exact mem_Ico.mpr (by omega)
    have hv : 0<(v.den:ℝ) := by exact_mod_cast v.pos
    have hlog : 1+Real.log (2*(v.den:ℝ)) ≤ W := by
      dsimp only [W]
      exact add_le_add_right (Real.log_le_log (by positivity) (by gcongr)) 1
    have hv' : 4*(K:ℝ)*H/v.den≤4*(K:ℝ)*H/Y := div_le_div_of_nonneg_left (by positivity) hY' (by exact_mod_cast hvY)
    calc _ = ∑ n ∈ (Icc 1 K).image (fun j : ℕ => (j:ℤ)),F n := by
           rw [sum_image (fun u _ w _ heq => Int.ofNat_inj.mp heq)]
           rfl
         _ ≤ ∑ n ∈ Ico (1:ℤ) (1+K), F n := sum_le_sum_of_subset_of_nonneg hmap
           (fun n _ _ => truncatedInv_nonneg hH (intDistance_nonneg _))
         _ ≤ _ := (sum_truncatedInv_intDistance_interval_le _ v.num v.den v.pos hvc hva 1 K H hH).trans (by
           calc _ ≤ (2*(K:ℝ)/v.den+1)*(2*H+4*(v.den:ℝ)*W) := by gcongr
                _ = 4*(K:ℝ)*H/v.den+2*H+(8*(K:ℝ)+4*v.den)*W := by field_simp; ring
                _ ≤ C := by dsimp only [C]; gcongr)
  have hbad (r : ℕ) (_ : r ∈ E) : (∑ j ∈ Icc 1 K,dispersionFrequency θ r H j) ≤ (K:ℝ)*H := calc
    _ ≤ ∑ _j ∈ Icc 1 K,H := sum_le_sum fun _ _ => truncatedInv_le_cap ..
    _ = _ := by simp
  have hnum : ((R \ E).card:ℝ)≤D := by exact_mod_cast (card_le_card (sdiff_subset.trans hR)).trans (by simp)
  rw [←sum_sdiff hsub]
  calc _ ≤ (∑ _r ∈ R \ E,C)+∑ _r ∈ E,(K:ℝ)*H := add_le_add (sum_le_sum hgood) (sum_le_sum hbad)
       _ = ((R \ E).card:ℝ)*C+(E.card:ℝ)*((K:ℝ)*H) := by simp
       _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hnum hC) (mul_le_mul_of_nonneg_right hcard (by positivity))

/-- Absolute Type II modulus average for boxes with unequal side lengths.
U bounds the number of steps of length r across the short side. M bounds
the length of the long progression divided by the common divisor of the
two inner moduli. The two sides need not exceed the product modulus. -/
theorem unbalanced_typeII_average (T V c D B U M G K J Y Z : ℕ)
    (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0<q) (hcop : IsCoprime a (q:ℤ))
    (ha : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) (hG : 0<G) (hY : 0<Y) (hZ : 0<Z)
    (R : Finset ℕ) (S : ℕ → Finset ℕ) (hR : R⊆Icc 1 D) (hS : ∀ r ∈ R, S r⊆Icc 1 B)
    (hu : ∀ r ∈ R, ∀ s ∈ S r, c.Coprime (r*s)) (hlen : ∀ r ∈ R, V/r≤U)
    (hcap : ∀ r ∈ R, ∀ s ∈ S r, ∀ t ∈ S r, T/(r*(s.lcm t))+1≤M*(s.gcd t))
    (hK : B^2*U≤K) (hJ : ∀ j ∈ Icc 1 K, j.divisors.card≤J)
    (hJS : ∀ r ∈ R, ∀ s ∈ S r, s.divisors.card≤J)
    (f g : ℕ → ℂ) (hf : ∀ m ∈ Ioc (T/2) T, ‖f m‖≤1) (hg : ∀ n ∈ Ioc (V/2) V, ‖g n‖≤1) :
    let H := (M:ℝ)*G
    let C := 4*(K:ℝ)*H/Y+2*H+(8*(K:ℝ)+4*Z)*(1+Real.log (2*(Z:ℝ)))
    let E := (Y:ℝ)*Real.sqrt (D+2*Real.sqrt (squarePairCost (Y*D^2) q Z))
    (∑ r ∈ R,∑ s ∈ S r, ‖dyadicBilinear T V (r*s) c f g θ‖)^2 ≤
      (D:ℝ)*T*V*(D*(M*J*(B:ℝ)^2+2*(U:ℝ)*M*(J*B^2)/G)+2*(J:ℝ)^2*(D*C+E*(K*H))) := by
  dsimp only
  let H := (M:ℝ)*G
  let F := fun r => ∑ j ∈ Icc 1 K,dispersionFrequency θ r H j
  let A := (M:ℝ)*J*(B:ℝ)^2+2*(U:ℝ)*M*(J*(B:ℝ)^2)/G
  let C := 4*(K:ℝ)*H/Y+2*H+(8*(K:ℝ)+4*Z)*(1+Real.log (2*(Z:ℝ)))
  let E := (Y:ℝ)*Real.sqrt (D+2*Real.sqrt (squarePairCost (Y*D^2) q Z))
  let rows := fun r => ∑ p ∈ S r ×ˢ Ioc (V/2) V, ∑ j ∈ S r ×ˢ Ioc (V/2) V, dispersionCost T r p.1 j.1 p.2 j.2 θ
  have hA : 0≤A := by dsimp only [A]; positivity
  have hn : (R.card:ℝ)≤D := by exact_mod_cast (card_le_card hR).trans_eq (by simp)
  have hrow (r : ℕ) (hr : r∈R) : rows r ≤ (V:ℝ)*(A+2*(J:ℝ)^2*F r) := by
    apply (unbalanced_dispersion_row T V r B G K J (mem_Icc.mp (hR hr)).1 hG θ M (Nat.cast_nonneg _) (S r) (hS r hr)
      (fun s hs t ht => by exact_mod_cast hcap r hr s hs t ht)
      ((Nat.mul_le_mul_left _ (hlen r hr)).trans hK) hJ (hJS r hr)).trans
    dsimp only [A,H,F]
    gcongr; exact_mod_cast hlen r hr
  have hsum : (∑ r ∈ R, rows r) ≤ (V:ℝ)*(D*A+2*(J:ℝ)^2*(D*C+E*(K*H))) := calc
    _ ≤ ∑ r ∈ R, (V:ℝ)*(A+2*(J:ℝ)^2*F r) := sum_le_sum hrow
    _ = (V:ℝ)*((R.card:ℝ)*A+2*(J:ℝ)^2*∑ r ∈ R,F r) := by
      rw [←mul_sum,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply add_le_add (mul_le_mul_of_nonneg_right hn hA) (mul_le_mul_of_nonneg_left _ (by positivity))
      exact dispersion_frequency_average θ a q hq hcop ha D Y Z K hY hZ R hR H (by dsimp [H]; positivity)
  have he := factored_dispersion_energy T V c θ R S (fun r hr => (mem_Icc.mp (hR hr)).1)
    (fun r hr s hs => ⟨(mem_Icc.mp (hS r hr hs)).1,hu r hr s hs⟩) f g hf hg
  apply he.trans
  calc _ ≤ (D:ℝ)*T*((V:ℝ)*(D*A+2*(J:ℝ)^2*(D*C+E*(K*H)))) := mul_le_mul
         (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)) hsum
         (sum_nonneg fun r _ => sum_nonneg fun p _ => sum_nonneg fun j _ => dispersion_cost_nonneg T r p.1 j.1 p.2 j.2 θ)
         (by positivity)
       _ = _ := by dsimp only [A,C,E,H]; ring

/-- The dyadic modulus shells give the progression cap in the dispersion estimate. -/
theorem dispersion_dyadic_cap (T D B M r s t : ℕ)
    (hr : r ∈ Ioc (D/2) D) (hs : s∈Ioc (B/2) B) (ht : t∈Ioc (B/2) B)
    (hcap : 8*T ≤ M*(D*B^2)) :
    T/(r*(s.lcm t))+1 ≤ (M+1)*(s.gcd t) := by
  obtain ⟨hr₁,hr₂⟩ := mem_Ioc.mp hr
  obtain ⟨hs₁,hs₂⟩ := mem_Ioc.mp hs
  obtain ⟨ht₁,ht₂⟩ := mem_Ioc.mp ht
  have hs0 : 0<s := by omega
  have ht0 : 0<t := by omega
  have hsize : D*B^2 ≤ 8*(r*(s*t)) := calc
    _ = D*(B*B) := by ring
    _ ≤ (2*r)*((2*s)*(2*t)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
    _ = _ := by ring
  have hlim : T≤M*(r*(s*t)) := by
    apply Nat.le_of_mul_le_mul_left (c:=8) _ (by decide)
    exact hcap.trans ((Nat.mul_le_mul_left M hsize).trans_eq (by ring))
  have hp : 0<r*(s.lcm t) := Nat.mul_pos (by omega) (Nat.lcm_pos hs0 ht0)
  have hm : M*(r*(s*t))=(M*(s.gcd t))*(r*(s.lcm t)) := by
    rw [show M*s.gcd t*(r*s.lcm t)=M*(r*(s.gcd t*s.lcm t)) by ring,Nat.gcd_mul_lcm]
  have hdiv : T/(r*s.lcm t) ≤ M*(s.gcd t) := Nat.le_of_mul_le_mul_right (by
    exact (Nat.div_mul_le_self T _).trans (hlim.trans_eq hm)) hp
  have hpos := Nat.gcd_pos_of_pos_left t hs0
  rw [Nat.add_mul,one_mul]
  omega

set_option maxRecDepth 4096 in
private theorem scale_cost (L q : ℕ) (hL : 2≤L) (hlo : L^200≤2*q) (hhi : q≤2*L^200) :
    let H := 1+Real.log (2*(L:ℝ)^312)
    (L:ℝ)^12*Real.sqrt ((L:ℝ)^150+
      2*Real.sqrt (squarePairCost (L^312) q (L^120))) ≤ 4*(L:ℝ)^138*H := by
  let x := (L:ℝ)
  let H := 1+Real.log (2*x^312)
  have h1 : 1≤x := by dsimp only [x]; exact_mod_cast (by omega : 1≤L)
  have hx := zero_lt_one.trans_le h1
  have hp (m n : ℕ) (h : m≤n) : x^m≤x^n := pow_le_pow_right₀ h1 h
  have hH : 1≤H := by
    dsimp only [H]
    linarith [Real.log_nonneg (show 1≤2*x^312 by nlinarith [one_le_pow₀ h1 (n:=312)])]
  have hH0 := zero_lt_one.trans_le hH
  have hn (m : ℕ) (hm : 1 ≤ m) : 2≤L^m := hL.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1≤L) hm)
  have hZ : L^120≤q := by
    have h : 2*L^120≤L^200 := calc
      _ ≤ L^80*L^120 := Nat.mul_le_mul_right _ (hn _ (by decide))
      _ = _ := by ring
    omega
  have hN : q≤L^312 := hhi.trans (calc
    _ ≤ L^112*L^200 := Nat.mul_le_mul_right _ (hn _ (by decide))
    _ = _ := by ring)
  have hcost : squarePairCost (L^312) q (L^120)≤30*x^504*H^4 := by
    have hb := squarePairCost_middle (pow_pos (by omega : 0<L) 120) hZ hN
    push_cast at hb
    apply hb.trans_eq
    dsimp only [H,x]
    field_simp
  have hs : Real.sqrt (squarePairCost (L^312) q (L^120))≤6*x^252*H^2 := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    apply hcost.trans
    calc 30*x^504*H^4 ≤ 36*x^504*H^4 := by gcongr; norm_num
         _ = _ := by ring
  have hs' : Real.sqrt (x^150+2*Real.sqrt (squarePairCost (L^312) q (L^120)))≤4*x^126*H := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    have hl := (hp 150 252 (by decide)).trans (le_mul_of_one_le_right (pow_nonneg hx.le 252) (one_le_pow₀ hH (n:=2)))
    calc _ ≤ x^252*H^2+2*(6*x^252*H^2) := add_le_add hl (mul_le_mul_of_nonneg_left hs (by norm_num))
         _ ≤ 16*(x^252*H^2) := by nlinarith only [mul_nonneg (pow_nonneg hx.le 252) (sq_nonneg H)]
         _ = _ := by ring
  calc _ ≤ x^12*(4*x^126*H) := mul_le_mul_of_nonneg_left hs' (pow_nonneg hx.le 12)
       _ = _ := by ring

set_option maxRecDepth 4096 in
private theorem unbalanced_scale_arithmetic {x j H : ℝ} (hx : 1≤x) (hj : 1≤j) (hH : 1≤H)
    {C E : ℝ} (hC : C≤350*x^292*H) (hE : E≤4*x^138*H) :
    x^150*(2*x^400)*(2*x^200)*
      (x^150*(17*x^70*j*(x^90)^2+2*(4*x^50)*(17*x^70)*(j*(x^90)^2)/x^4)+
        2*j^2*(x^150*C+E*((4*x^230)*(17*x^70*x^4)))) ≤ (75*x^598*j*H)^2 := by
  have hx0 := zero_lt_one.trans_le hx
  have hj0 := zero_lt_one.trans_le hj
  have hH0 := zero_lt_one.trans_le hH
  have hpow (a b : ℕ) (h : a≤b) : x^a≤x^b := pow_le_pow_right₀ hx h
  have hmain : 17*x^70*j*(x^90)^2+2*(4*x^50)*(17*x^70)*(j*(x^90)^2)/x^4 ≤ 153*j*x^296 := calc
    _ = 17*j*x^250+136*j*x^296 := by field_simp; ring
    _ ≤ 17*j*x^296+136*j*x^296 := add_le_add (mul_le_mul_of_nonneg_left (hpow 250 296 (by decide)) (by positivity)) le_rfl
    _ = _ := by ring
  have hfreq : x^150*C+E*((4*x^230)*(17*x^70*x^4)) ≤ 622*x^442*H := calc
    _ ≤ x^150*(350*x^292*H)+(4*x^138*H)*((4*x^230)*(17*x^70*x^4)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hC (pow_nonneg hx0.le _)) (mul_le_mul_of_nonneg_right hE (by positivity))
    _ = _ := by ring
  have hj2 : j≤j^2*H := calc
    j ≤ j*j := le_mul_of_one_le_right hj0.le hj
    _ ≤ _ := by rw [pow_two]; exact le_mul_of_one_le_right (by positivity) hH
  have hf' : x^150*(153*j*x^296)+2*j^2*(622*x^442*H) ≤ 1397*(x^446)*(j^2*H) := calc
    _ = 153*x^446*j+1244*x^442*(j^2*H) := by ring
    _ ≤ 153*x^446*(j^2*H)+1244*x^446*(j^2*H) := add_le_add (mul_le_mul_of_nonneg_left hj2 (by positivity)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow 442 446 (by decide)) (by norm_num)) (by positivity))
    _ = _ := by ring
  calc _ ≤ x^150*(2*x^400)*(2*x^200)*(1397*x^446*(j^2*H)) :=
         mul_le_mul_of_nonneg_left ((add_le_add (mul_le_mul_of_nonneg_left hmain (pow_nonneg hx0.le _))
           (mul_le_mul_of_nonneg_left hfreq (by positivity))).trans hf') (by positivity)
       _ = 5588*(x^1196*j^2)*H := by ring
       _ ≤ 5625*(x^1196*j^2)*(H*H) := by
         apply mul_le_mul _ (le_mul_of_one_le_right hH0.le hH) hH0.le (by positivity)
         gcongr; norm_num
       _ = _ := by ring

set_option maxRecDepth 4096 in
/-- For X of scale L to the 600, the long variable can be as large as X to
the two thirds, while the short variable has size X to the one third and
is shorter than the product modulus. The two modulus factors have sizes
X to the one fourth and X to the three twentieths. -/
theorem asymmetric_gap_average (L T V c q J : ℕ) (hL : 2≤L) (hJ : 1≤J)
    (hT : T≤2*L^400) (hV : V≤2*L^200) (hlo : L^200≤2*q) (hhi : q≤2*L^200)
    (θ : ℝ) (a : ℤ) (hcop : IsCoprime a (q:ℤ)) (ha : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2)
    (R : Finset ℕ) (S : ℕ → Finset ℕ) (hR : R⊆Ioc (L^150/2) (L^150))
    (hS : ∀ r ∈ R, S r⊆Ioc (L^90/2) (L^90)) (hu : ∀ r ∈ R, ∀ s ∈ S r, c.Coprime (r*s))
    (hdiv : ∀ j ∈ Icc 1 (4*L^230), j.divisors.card≤J)
    (f g : ℕ → ℂ) (hf : ∀ m ∈ Ioc (T/2) T, ‖f m‖≤1) (hg : ∀ n ∈ Ioc (V/2) V, ‖g n‖≤1) :
    (∑ r ∈ R,∑ s ∈ S r, ‖dyadicBilinear T V (r*s) c f g θ‖) ≤
      75*(L:ℝ)^598*J*(1+Real.log (2*(L:ℝ)^312)) := by
  let x := (L:ℝ)
  let H := 1+Real.log (2*x^312)
  let C := 4*(4*x^230)*(17*x^70*x^4)/x^12+2*(17*x^70*x^4)+
    (8*(4*x^230)+4*x^120)*(1+Real.log (2*x^120))
  let E := x^12*Real.sqrt (x^150+2*Real.sqrt (squarePairCost (L^312) q (L^120)))
  have hL0 : 0<L := by omega
  have h1 : 1≤x := by dsimp only [x]; exact_mod_cast (by omega : 1≤L)
  have hx := zero_lt_one.trans_le h1
  have hH : 1≤H := by
    dsimp only [H]
    linarith [Real.log_nonneg (show 1≤2*x^312 by nlinarith [one_le_pow₀ h1 (n:=312)])]
  have hH0 := zero_lt_one.trans_le hH
  have hp (u v : ℕ) (h : u≤v) : x^u≤x^v := pow_le_pow_right₀ h1 h
  have hC : C≤350*x^292*H := by
    have hl : 1+Real.log (2*x^120)≤H := add_le_add_right (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (hp 120 312 (by decide)) (by norm_num))) 1
    dsimp only [C]
    calc _ ≤ 4*(4*x^230)*(17*x^70*x^4)/x^12+2*(17*x^70*x^4)+(8*(4*x^230)+4*x^120)*H := by gcongr
         _ = 272*x^292+34*x^74+(32*x^230+4*x^120)*H := by field_simp; ring
         _ ≤ 272*x^292*H+34*x^292*H+(32*x^292+4*x^292)*H := by
           have h' := le_mul_of_one_le_right (pow_nonneg hx.le 292) hH
           have h'' := (hp 74 292 (by decide)).trans h'
           have h₁ := hp 230 292 (by decide)
           have h₂ := hp 120 292 (by decide)
           nlinarith only [h',h'',mul_le_mul_of_nonneg_right h₁ hH0.le,mul_le_mul_of_nonneg_right h₂ hH0.le]
         _ ≤ _ := by nlinarith only [mul_nonneg (pow_nonneg hx.le 292) hH0.le]
  have hE : E≤4*x^138*H := scale_cost L q hL hlo hhi
  have hq : 0<q := by have := pow_pos hL0 200; omega
  have hrc (r : ℕ) (hr : r∈R) : r ∈ Icc 1 (L^150) := by
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (hR hr)
    exact mem_Icc.mpr ⟨by omega,h2⟩
  have hsc (r : ℕ) (hr : r∈R) (s : ℕ) (hs : s∈S r) : s ∈ Icc 1 (L^90) := by
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (hS r hr hs)
    exact mem_Icc.mpr ⟨by omega,h2⟩
  have hU (r : ℕ) (hr : r∈R) : V/r≤4*L^50 := by
    have hr0 := (mem_Ioc.mp (hR hr)).1
    apply Nat.le_of_mul_le_mul_right (c:=L^150) _ (pow_pos hL0 _)
    calc V/r*L^150 ≤ V/r*(2*r) := Nat.mul_le_mul_left _ (by omega)
         _ = 2*(V/r*r) := by ring
         _ ≤ 2*(2*L^200) := Nat.mul_le_mul_left _ ((Nat.div_mul_le_self ..).trans hV)
         _ = _ := by ring
  have hcap (r : ℕ) (hr : r∈R) (s : ℕ) (hs : s∈S r) (t : ℕ) (ht : t∈S r) :
      T/(r*s.lcm t)+1≤17*L^70*(s.gcd t) := by
    have h := dispersion_dyadic_cap T (L^150) (L^90) (16*L^70) r s t (hR hr) (hS r hr hs) (hS r hr ht)
      ((Nat.mul_le_mul_left 8 hT).trans_eq (by ring))
    have hp := pow_pos hL0 70
    exact h.trans (Nat.mul_le_mul_right _ (by omega))
  have hJ' (r : ℕ) (hr : r∈R) (s : ℕ) (hs : s∈S r) : s.divisors.card≤J := by
    have hl := mem_Icc.mp (hsc _ hr _ hs)
    have hpow : L^90≤L^230 := pow_le_pow_right₀ (by omega : 1≤L) (by decide)
    exact hdiv _ (mem_Icc.mpr ⟨hl.1,by omega⟩)
  have hb := unbalanced_typeII_average T V c (L^150) (L^90) (4*L^50) (17*L^70) (L^4) (4*L^230) J (L^12) (L^120)
    θ a q hq hcop ha (pow_pos hL0 _) (pow_pos hL0 _) (pow_pos hL0 _) R S (fun _ h => hrc _ h)
    (fun _ h _ h' => hsc _ h _ h') hu hU hcap (by apply le_of_eq; ring) hdiv hJ' f g hf hg
  have hT' : (T:ℝ)≤2*x^400 := by dsimp only [x]; exact_mod_cast hT
  have hV' : (V:ℝ)≤2*x^200 := by dsimp only [x]; exact_mod_cast hV
  have hNN : 0≤C := by
    dsimp only [C]
    have hlog := Real.log_nonneg (show 1≤2*x^120 by nlinarith [one_le_pow₀ h1 (n:=120)])
    positivity
  have hEE : 0≤E := by dsimp only [E]; positivity
  have hN : L^12*(L^150)^2=L^312 := by ring
  dsimp only at hb
  rw [hN] at hb
  push_cast at hb
  apply (sq_le_sq₀ (sum_nonneg fun r _ => sum_nonneg fun s _ => norm_nonneg _)
    (show 0≤75*x^598*J*H by positivity)).mp
  apply hb.trans
  change x^150*T*V*
    (x^150*(17*x^70*J*(x^90)^2+2*(4*x^50)*(17*x^70)*(J*(x^90)^2)/x^4)+
      2*(J:ℝ)^2*(x^150*C+E*((4*x^230)*(17*x^70*x^4)))) ≤ _
  apply le_trans _ (unbalanced_scale_arithmetic h1 (show (1:ℝ)≤J by exact_mod_cast hJ) hH hC hE)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  gcongr

set_option maxRecDepth 4096 in
/-- The divisor-bounded Type II sum saves a full factor L against the
scale X = L to the 600, uniformly in the signs at every factored modulus. -/
theorem asymmetric_gap_sieve_bound :
    ∃ C : ℝ, 0<C ∧ ∀ L T V c q : ℕ, 2≤L → T≤2*L^400 → V≤2*L^200 →
      L^200≤2*q → q≤2*L^200 → ∀ θ : ℝ, ∀ a : ℤ, IsCoprime a (q:ℤ) → |θ-(a:ℝ)/q|≤1/(q:ℝ)^2 →
      ∀ (R : Finset ℕ) (S : ℕ → Finset ℕ), R⊆Ioc (L^150/2) (L^150) →
      (∀ r ∈ R, S r⊆Ioc (L^90/2) (L^90)) → (∀ r ∈ R, ∀ s ∈ S r, c.Coprime (r*s)) →
      ∀ f g : ℕ → ℂ, SieveCoefficient f → SieveCoefficient g →
      (∑ r ∈ R, ∑ s ∈ S r, ‖dyadicBilinear T V (r*s) c f g θ‖) ≤ C*(L:ℝ)^599 := by
  obtain ⟨A,hA,hτ⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow (by norm_num : (0:ℝ)<1/3000)
  let B := A*(401*1801)
  refine ⟨75*(A+1)*B^2*(313*1801),by dsimp only [B]; positivity,?_⟩
  intro L T V c q hL hT hV hlo hhi θ a hcop ha R S hR hS hu f g hf hg
  let x := (L:ℝ)
  let u := x^(1/6:ℝ)
  let J := ⌈A*u⌉₊
  let W := B*u^2
  have hx : 2≤x := by dsimp only [x]; exact_mod_cast hL
  have hx1 : 1≤x := by linarith
  have hx0 := zero_lt_one.trans_le hx1
  have hL1 : 1≤L := by omega
  have hu1 : 1≤u := Real.one_le_rpow hx1 (by norm_num : (0:ℝ)≤1/6)
  have hu0 : 0<u := zero_lt_one.trans_le hu1
  have hW : 0<W := by dsimp only [W,B]; positivity
  have hlog : 1+Real.log x ≤ 1801*u := (log_scale_bound hx1).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by norm_num))
  have hpow (a b : ℕ) (h : a≤b) : L^a≤L^b := pow_le_pow_right₀ hL1 h
  have hbig : 4*L^230≤L^401 := calc
    _ ≤ L^2*L^230 := Nat.mul_le_mul_right _ (by nlinarith only [Nat.pow_le_pow_left hL 2])
    _ = L^232 := by ring
    _ ≤ _ := hpow _ _ (by decide)
  have hsize {n : ℕ} (hn : n≤L^401) : (n:ℝ)≤x^401 := by dsimp only [x]; exact_mod_cast hn
  have hd (n : ℕ) (hpos : 0<n) (hn : n≤L^401) : (n.divisors.card:ℝ)≤A*u := by
    apply (hτ n hpos.ne').trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    calc _ ≤ (x^401)^(1/3000:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) (hsize hn) (by norm_num)
         _ = x^((401:ℝ)*(1/3000)) := by rw [←Real.rpow_natCast x 401,←Real.rpow_mul hx0.le]; norm_num
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hJ : 1≤J := Nat.ceil_pos.mpr (mul_pos hA hu0)
  have hJu : (J:ℝ)≤(A+1)*u := calc
    _ ≤ A*u+1 := (Nat.ceil_lt_add_one (mul_nonneg hA.le hu0.le)).le
    _ ≤ _ := by nlinarith
  have hdiv (j : ℕ) (hj : j∈Icc 1 (4*L^230)) : j.divisors.card≤J := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact (hd j (mem_Icc.mp hj).1 ((mem_Icc.mp hj).2.trans hbig)).trans (Nat.le_ceil _)
  have hT' : T≤L^401 := hT.trans (calc
    _ ≤ L*L^400 := Nat.mul_le_mul_right _ hL
    _ = _ := by ring)
  have hV' : V≤L^401 := hV.trans (calc
    _ ≤ L*L^200 := Nat.mul_le_mul_right _ hL
    _ = L^201 := by ring
    _ ≤ _ := hpow _ _ (by decide))
  have hcoeff (a : ℕ → ℂ) (ha : SieveCoefficient a) (N : ℕ) (hN : N≤L^401) (n : ℕ) (hn : n∈Ioc (N/2) N) :
      ‖a n/(W:ℂ)‖≤1 := by
    obtain ⟨hn₀,hn₁⟩ := mem_Ioc.mp hn
    have hnpos : 0<n := by omega
    have hnlog : 1+Real.log n ≤ (401*1801)*u := calc
      _ ≤ 1+Real.log (x^401) := add_le_add_right (Real.log_le_log (by exact_mod_cast hnpos) (hsize (hn₁.trans hN))) 1
      _ = 1+401*Real.log x := by rw [Real.log_pow]; norm_num
      _ ≤ _ := by linarith
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hW,div_le_one hW]
    calc _ ≤ _ := ha n hnpos
         _ ≤ (A*u)*((401*1801)*u) := mul_le_mul (hd _ hnpos (hn₁.trans hN)) hnlog
           (by have : (1:ℝ)≤n := by exact_mod_cast hnpos
               linarith [Real.log_nonneg this]) (by positivity)
         _ = _ := by dsimp only [W,B]; ring
  have hlog' : 1+Real.log (2*x^312) ≤ (313*1801)*u := calc
    _ ≤ 1+Real.log (x^313) := add_le_add_right (Real.log_le_log (by positivity)
      (calc 2*x^312 ≤ x*x^312 := mul_le_mul_of_nonneg_right hx (pow_nonneg hx0.le _)
            _ = _ := by ring)) 1
    _ = 1+313*Real.log x := by rw [Real.log_pow]; norm_num
    _ ≤ _ := by linarith
  have hb := asymmetric_gap_average L T V c q J hL hJ hT hV hlo hhi θ a hcop ha R S hR hS hu hdiv
    (fun m => f m/W) (fun n => g n/W) (hcoeff f hf T hT') (hcoeff g hg V hV')
  have hs := mul_le_mul_of_nonneg_left hb (sq_nonneg W)
  have hpower : u^6=x := by dsimp only [u]; rw [←Real.rpow_mul_natCast hx0.le]; norm_num
  calc _ = W^2* ∑ r ∈ R,∑ s ∈ S r, ‖dyadicBilinear T V (r*s) c (fun m => f m/W) (fun n => g n/W) θ‖ := by
         rw [mul_sum]
         apply sum_congr rfl
         intro r _
         rw [mul_sum]
         apply sum_congr rfl
         intro s _
         rw [dyadic_rescale T V (r*s) c f g θ hW,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hW]
       _ ≤ _ := hs
       _ ≤ W^2*(75*x^598*((A+1)*u)*((313*1801)*u)) := by
         apply mul_le_mul_of_nonneg_left _ (sq_nonneg W)
         apply mul_le_mul _ hlog' _ (by positivity)
         · exact mul_le_mul_of_nonneg_left hJu (by positivity)
         · exact add_nonneg zero_le_one (Real.log_nonneg ((one_le_pow₀ hx1 (n:=312)).trans
             (le_mul_of_one_le_left (pow_nonneg hx0.le _) (by norm_num))))
       _ = (75*(A+1)*B^2*(313*1801))*(x^598*u^6) := by dsimp only [W]; ring
       _ = _ := by rw [hpower]; ring

/-- The actual shifted congruence used by the divisor expansion of the
Chen sieve. The integer shift is applied to the product before testing divisibility. -/
def shiftedDyadic (T V d : ℕ) (f g : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ m ∈ Ioc (T/2) T, ∑ n ∈ Ioc (V/2) V, if d ∣ m*n+2 then
    f m*g n*HyperbolaCorrelation.phase (θ*m*n) else 0

private theorem common_shift (L : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ)
    (hR : R⊆Ioc (L^150/2) (L^150)) (hS : ∀ r ∈ R, S r⊆Ioc (L^90/2) (L^90))
    (ho : ∀ r ∈ R, ∀ s ∈ S r, (r*s).Coprime 2) :
    ∃ c : ℕ, ∀ r ∈ R, ∀ s ∈ S r, c.Coprime (r*s) ∧ ∀ n : ℕ, Nat.ModEq (r*s) n c ↔ r*s ∣ n+2 := by
  let P := ∏ r ∈ R,∏ s ∈ S r,r*s
  have hP : 0<P := prod_pos (fun r hr => prod_pos (fun s hs =>
    Nat.mul_pos (by have := (mem_Ioc.mp (hR hr)).1; omega) (by have := (mem_Ioc.mp (hS r hr hs)).1; omega)))
  let c := 2*P-2
  have he : c+2=2*P := by dsimp [c]; omega
  refine ⟨c,?_⟩
  intro r hr s hs
  let d := r*s
  have hd : d∣P := (dvd_prod_of_mem (fun t => r*t) hs).trans (dvd_prod_of_mem (fun j => ∏ i ∈ S j,j*i) hr)
  have hdc : d ∣ c+2 := he ▸ dvd_mul_of_dvd_right hd 2
  have hh : Nat.ModEq d (c+2) 0 := Nat.modEq_zero_iff_dvd.mpr hdc
  constructor
  · have hg := Nat.gcd_dvd_right c d
    have h2 : (c.gcd d)∣2 := (Nat.dvd_add_right (Nat.gcd_dvd_left c d)).mp (hg.trans hdc)
    have h1 := Nat.dvd_gcd hg h2
    rw [show d.gcd 2=1 from ho r hr s hs] at h1
    exact Nat.dvd_one.mp h1
  · intro n
    exact ⟨fun hn => Nat.modEq_zero_iff_dvd.mp ((hn.add_right 2).trans hh),
      fun hn => ((Nat.modEq_zero_iff_dvd.mpr hn).trans hh.symm).add_right_cancel' 2⟩

/-- The full signed shifted-divisor block at the asymmetric scales, tested
on a Fourier frequency with denominator of size X to the one third. -/
theorem shifted_asymmetric_gap :
    ∃ C : ℝ, 0<C ∧ ∀ L T V q : ℕ, 2≤L → T≤2*L^400 → V≤2*L^200 →
      L^200≤2*q → q≤2*L^200 → ∀ θ : ℝ, ∀ a : ℤ, IsCoprime a (q:ℤ) → |θ-(a:ℝ)/q|≤1/(q:ℝ)^2 →
      ∀ (R : Finset ℕ) (S : ℕ → Finset ℕ), R⊆Ioc (L^150/2) (L^150) →
      (∀ r ∈ R, S r⊆Ioc (L^90/2) (L^90)) → (∀ r ∈ R, ∀ s ∈ S r, (r*s).Coprime 2) →
      ∀ w : ℕ → ℕ → ℂ, (∀ r ∈ R, ∀ s ∈ S r, ‖w r s‖≤1) →
      ∀ f g : ℕ → ℂ, SieveCoefficient f → SieveCoefficient g →
      ‖∑ r ∈ R, ∑ s ∈ S r, w r s * shiftedDyadic T V (r*s) f g θ‖ ≤ C*(L:ℝ)^599 := by
  obtain ⟨C,hC,hb⟩ := asymmetric_gap_sieve_bound
  refine ⟨C,hC,?_⟩
  intro L T V q hL hT hV hlo hhi θ a hcop ha R S hR hS ho w hw f g hf hg
  obtain ⟨c,hc⟩ := common_shift L R S hR hS ho
  apply (norm_sum_le ..).trans
  apply le_trans _ (hb L T V c q hL hT hV hlo hhi θ a hcop ha R S hR hS
    (fun r hr s hs => (hc r hr s hs).1) f g hf hg)
  apply sum_le_sum
  intro r hr
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro s hs
  have he : dyadicBilinear T V (r*s) c f g θ=shiftedDyadic T V (r*s) f g θ := by
    unfold dyadicBilinear shiftedDyadic
    simp only [(hc r hr s hs).2]
  rw [he,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw r hr s hs)

private def rectSum (T V : ℕ) (K : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Ioc (T/2) T, ∑ n ∈ Ioc (V/2) V, f m*g n*K m n

private theorem rect_scale_right (T V : ℕ) (K : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) (z : ℂ) :
    rectSum T V K f (fun n => z*g n)=z*rectSum T V K f g := by
  unfold rectSum
  simp only [mul_sum]
  exact sum_congr rfl (fun m _ => sum_congr rfl (fun n _ => by ring))

/-- The Fourier coefficient of the actual shifted divisor weight at m n. -/
def shiftedKernel (R : Finset ℕ) (S : ℕ → Finset ℕ) (w : ℕ → ℕ → ℂ) (θ : ℝ) (m n : ℕ) : ℂ :=
  HyperbolaCorrelation.phase (θ*m*n)*(∑ r ∈ R,∑ s ∈ S r,if r*s ∣ m*n+2 then w r s else 0)

private theorem shifted_rect (T V : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (w : ℕ → ℕ → ℂ)
    (θ : ℝ) (f g : ℕ → ℂ) :
    rectSum T V (shiftedKernel R S w θ) f g=∑ r ∈ R,∑ s ∈ S r,w r s*shiftedDyadic T V (r*s) f g θ := by
  simp only [rectSum,shiftedKernel,shiftedDyadic,mul_sum]
  simp only [sum_comm (s:=S _) (t:=Ioc (T/2) T)]
  rw [sum_comm (s:=R) (t:=Ioc (T/2) T)]
  apply sum_congr rfl
  intro m _
  simp only [sum_comm (s:=S _) (t:=Ioc (V/2) V)]
  rw [sum_comm (s:=R) (t:=Ioc (V/2) V)]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  by_cases h : r*s ∣ m*n+2 <;> simp [h]; ring

private theorem interval_residue_one {p : ℕ} [NeZero p] {a b m : ℕ} (hb : b<p) (hm : m<p) :
    (if a< m ∧ m≤b then (1:ℂ) else 0) =
      (B13BoundedStepProductSavingProof.intIntervalResidueCount p a b (m:ZMod p):ℂ) := by
  have matching : ((Ioc (a:ℤ) (b:ℤ)).filter (fun t : ℤ => (t:ZMod p)=(m:ZMod p))) =
      (Ioc (a:ℤ) (b:ℤ)).filter (fun t => t=(m:ℤ)) := by
    ext t
    simp only [mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨hl,hu⟩,he⟩
      have hm' : (0:ℤ)≤ m := by positivity
      have hp' : (m:ℤ)<p := by exact_mod_cast hm
      have ht' : t<(p:ℤ) := hu.trans_lt (by exact_mod_cast hb)
      have ht0 := (Int.natCast_nonneg a).trans hl.le
      have hz := (ZMod.intCast_eq_intCast_iff t m p).mp (by simpa only [Int.cast_natCast] using he)
      exact ⟨⟨hl,hu⟩,Eq.trans (Int.emod_eq_of_lt ht0 ht').symm (Eq.trans hz (Int.emod_eq_of_lt hm' hp'))⟩
    · rintro ⟨hh,rfl⟩
      exact ⟨hh,by simp⟩
  unfold B13BoundedStepProductSavingProof.intIntervalResidueCount
  rw [matching]
  by_cases h : a< m ∧ m≤b
  · have hh : (m:ℤ)∈Ioc (a:ℤ) (b:ℤ) := mem_Ioc.mpr (by exact_mod_cast h)
    have he : (Ioc (a:ℤ) (b:ℤ)).filter (fun t => t=(m:ℤ)) = {(m:ℤ)} := by
      ext t
      simp only [mem_filter,mem_singleton]
      exact ⟨And.right,fun e => ⟨e ▸ hh,e⟩⟩
    simp [h,he]
  · have hh : (m:ℤ)∉Ioc (a:ℤ) (b:ℤ) := fun hm => h (by exact_mod_cast mem_Ioc.mp hm)
    have he : (Ioc (a:ℤ) (b:ℤ)).filter (fun t => t=(m:ℤ)) = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun t ht => hh ((mem_filter.mp ht).2 ▸ (mem_filter.mp ht).1))
    simp [h,he]

open B13BoundedStepProductSavingProof in
set_option maxHeartbeats 700000 in
private theorem gated_rect (T V : ℕ) (K : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) (lo hi : ℕ → ℕ)
    (Q : ℝ) (hQ : 0≤Q) (hrect : ∀ a b : ℕ → ℂ, (∀ i, ‖a i‖≤‖f i‖) → (∀ i, ‖b i‖≤‖g i‖) →
      ‖rectSum T V K a b‖≤Q) :
    ‖rectSum T V (fun m n => if lo n< m ∧ m≤hi n then K m n else 0) f g‖ ≤
      (2+Real.log (T+1:ℕ))*Q := by
  let p := T+1
  have : NeZero p := ⟨Nat.succ_ne_zero T⟩
  let U := (univ : Finset (ZMod p)).filter (fun h => h≠0)
  let a := fun n => min T (lo n)
  let b := fun n => max (a n) (min T (hi n))
  let z := fun n => (((b n:ℤ)-a n:ℤ):ℂ)/(p:ℂ)
  let u := fun (h : ZMod p) (m : ℕ) => ZMod.stdAddChar (-(h*(m:ZMod p)))
  let v := fun h n => intIntervalFourierCoefficient p (a n) (b n) h
  let D := fun (h : ZMod p) => 1/(2*(min h.val (p-h.val):ℕ):ℝ)
  have hp : 0<(p:ℝ) := by exact_mod_cast (Nat.succ_pos T)
  have hbounds (n : ℕ) : a n≤b n ∧ b n≤T := ⟨le_max_left ..,max_le (min_le_left ..) (min_le_left ..)⟩
  have hpoint (m n : ℕ) (hm : m∈Ioc (T/2) T) : (if lo n< m ∧ m≤hi n then (1:ℂ) else 0) =
      z n+∑ h ∈ U,u h m*v h n := by
    have hmT := (mem_Ioc.mp hm).2
    have he : lo n< m ∧ m≤hi n ↔ a n< m ∧ m≤b n := by dsimp only [a,b]; omega
    simp only [he]
    rw [interval_residue_one (p:=p) (Nat.lt_succ_of_le (hbounds n).2) (Nat.lt_succ_of_le hmT)]
    exact int_interval_residue_count_fourier p (by exact_mod_cast (hbounds n).1) _
  have hex : rectSum T V (fun m n => if lo n< m ∧ m≤hi n then K m n else 0) f g =
      rectSum T V K f (fun n => g n*z n)+∑ h ∈ U,rectSum T V K (fun m => f m*u h m) (fun n => g n*v h n) := by
    have hper (m n : ℕ) (hm : m∈Ioc (T/2) T) : f m*g n*(if lo n< m ∧ m≤hi n then K m n else 0) =
        f m*(g n*z n)*K m n+∑ h ∈ U,(f m*u h m)*(g n*v h n)*K m n := by
      calc _ = (f m*g n*K m n)*(if lo n< m ∧ m≤hi n then (1:ℂ) else 0) := by split_ifs <;> simp
           _ = _ := by
             rw [hpoint _ _ hm,mul_add,mul_sum]
             apply congrArg₂ (·+·)
             · ring
             · apply sum_congr rfl
               intro h _
               ring
    unfold rectSum
    rw [sum_comm (s:=U) (t:=Ioc (T/2) T),←sum_add_distrib]
    apply sum_congr rfl
    intro m hm
    rw [sum_comm (s:=U) (t:=Ioc (V/2) V),←sum_add_distrib]
    exact sum_congr rfl (fun n _ => hper m n hm)
  have hz (n : ℕ) : ‖z n‖≤1 := by
    dsimp only [z]
    rw [norm_div,Complex.norm_intCast,Complex.norm_natCast,abs_of_nonneg (by exact_mod_cast (sub_nonneg.mpr (show (a n:ℤ)≤b n by exact_mod_cast (hbounds n).1))),div_le_one hp]
    exact_mod_cast (show (b n:ℤ)-a n≤p by dsimp only [p]; have := (hbounds n).2; omega)
  have h0 := hrect f (fun n => g n*z n) (fun _ => le_rfl) (fun n => by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hz _))
  have hfreq (h : ZMod p) (hh : h∈U) :
      ‖rectSum T V K (fun m => f m*u h m) (fun n => g n*v h n)‖≤D h*Q := by
    have hne := (mem_filter.mp hh).2
    have hmin : 0< min h.val (p-h.val) := lt_min (ZMod.val_pos.mpr hne) (Nat.sub_pos_of_lt (ZMod.val_lt h))
    have hd : 0<D h := by dsimp only [D]; positivity
    let b' := fun n => (g n*v h n)/(D h:ℂ)
    have hf' (m : ℕ) : ‖f m*u h m‖≤‖f m‖ := by rw [norm_mul,show ‖u h m‖=1 from norm_stdAddChar_eq_one ..,mul_one]
    have hg' (n : ℕ) : ‖b' n‖≤‖g n‖ := by
      dsimp only [b']
      rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,div_le_iff₀ hd]
      exact mul_le_mul_of_nonneg_left (norm_int_interval_fourier_coefficient_le p _ _ hne) (norm_nonneg _)
    have hres (n : ℕ) : (D h:ℂ)*b' n=g n*v h n := by
      have hd' : (D h:ℂ)≠0 := by exact_mod_cast hd.ne'
      dsimp only [b']
      field_simp
    have he := rect_scale_right T V K (fun m => f m*u h m) b' (D h)
    simp only [hres] at he
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left (hrect _ _ hf' hg') hd.le
  rw [hex]
  apply (norm_add_le ..).trans
  calc _ ≤ Q+∑ h ∈ U,D h*Q := add_le_add h0 ((norm_sum_le ..).trans (sum_le_sum hfreq))
       _ ≤ _ := by
         rw [←sum_mul]
         have hw : (∑ h ∈ U,D h)≤1+Real.log p := sum_inv_min_val_le p
         calc _ ≤ Q+(1+Real.log p)*Q := add_le_add_right (mul_le_mul_of_nonneg_right hw hQ) _
              _ = _ := by dsimp only [p]; ring

/-- Shifted Type II block in the original product interval. -/
def productShiftedBlock (X T V : ℕ) (R : Finset ℕ) (S : ℕ → Finset ℕ) (w : ℕ → ℕ → ℂ)
    (f g : ℕ → ℂ) (θ : ℝ) : ℂ :=
  rectSum T V (fun m n => if X/2 < m*n ∧ m*n≤X then shiftedKernel R S w θ m n else 0) f g

/-- Restoring the hyperbolic product restriction costs a single logarithm,
uniformly in its endpoints and in both coefficient sequences. -/
theorem asymmetric_product_bound :
    ∃ C : ℝ, 0<C ∧ ∀ L X T V q : ℕ, 2≤L → T≤2*L^400 → V≤2*L^200 →
      L^200≤2*q → q≤2*L^200 → ∀ θ : ℝ, ∀ a : ℤ, IsCoprime a (q:ℤ) → |θ-(a:ℝ)/q|≤1/(q:ℝ)^2 →
      ∀ (R : Finset ℕ) (S : ℕ → Finset ℕ), R⊆Ioc (L^150/2) (L^150) →
      (∀ r ∈ R, S r⊆Ioc (L^90/2) (L^90)) → (∀ r ∈ R, ∀ s ∈ S r, (r*s).Coprime 2) →
      ∀ w : ℕ → ℕ → ℂ, (∀ r ∈ R, ∀ s ∈ S r, ‖w r s‖≤1) →
      ∀ f g : ℕ → ℂ, SieveCoefficient f → SieveCoefficient g →
      ‖productShiftedBlock X T V R S w f g θ‖ ≤ (2+Real.log (T+1:ℕ))*(C*(L:ℝ)^599) := by
  obtain ⟨C,hC,hb⟩ := shifted_asymmetric_gap
  refine ⟨C,hC,?_⟩
  intro L X T V q hL hT hV hlo hhi θ a hcop ha R S hR hS ho w hw f g hf hg
  let K := shiftedKernel R S w θ
  let lo := fun n : ℕ => (X/2)/n
  let hi := fun n : ℕ => X/n
  have he : productShiftedBlock X T V R S w f g θ =
      rectSum T V (fun m n => if lo n < m ∧ m≤hi n then K m n else 0) f g := by
    unfold productShiftedBlock rectSum
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro n hn
    have hn0 : 0<n := by have := (mem_Ioc.mp hn).1; omega
    have heq : lo n < m ∧ m≤hi n ↔ X/2 < m*n ∧ m*n≤X := by
      dsimp only [lo,hi]
      rw [Nat.div_lt_iff_lt_mul hn0,Nat.le_div_iff_mul_le hn0]
    simp only [heq,K]
  rw [he]
  apply gated_rect T V K f g lo hi _ (by positivity)
  intro u v huf hvg
  rw [show K=shiftedKernel R S w θ from rfl,shifted_rect]
  exact hb L T V q hL hT hV hlo hhi θ a hcop ha R S hR hS ho w hw u v
    (fun n hn => (huf n).trans (hf n hn)) (fun n hn => (hvg n).trans (hg n hn))

private theorem band_exception_mass {m : ℕ} [NeZero m] (A : Finset (ZMod m)) (F h : ZMod m → ℂ)
    (N H η : ℝ) (hN : 0≤N) (hη : 0<η) (hf : ∀ b ∈ A, ‖F b‖≤H) (hh : (∑ j : ZMod m, ‖h j‖^2)≤N) :
    let E := (univ : Finset (ZMod m)).filter (fun n => η*N<‖PrimeFourier.band A F h n‖)
    (E.card:ℝ)*(η*N)^2 ≤ H^2*N := by
  let E := (univ : Finset (ZMod m)).filter (fun n => η*N<‖PrimeFourier.band A F h n‖)
  have he : (E.card:ℝ)*(η*N)^2 ≤ ∑ n : ZMod m, ‖PrimeFourier.band A F h n‖^2 := calc
    _ = ∑ _n ∈ E,(η*N)^2 := by simp
    _ ≤ ∑ n ∈ E,‖PrimeFourier.band A F h n‖^2 := sum_le_sum fun n hn =>
      pow_le_pow_left₀ (mul_nonneg hη.le hN) (mem_filter.mp hn).2.le 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  exact he.trans ((PrimeFourier.band_energy A F h hf).trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _)))

set_option maxRecDepth 4096 in
/-- Parseval on the unbalanced contribution with its original product cutoff,
shifted divisor conditions, both weights and both modulus sums. -/
theorem asymmetric_product_convolution :
    ∃ C : ℝ, 0<C ∧ ∀ L X T V : ℕ, 2≤L → T≤2*L^400 → V≤2*L^200 →
      ∀ (R : Finset ℕ) (S : ℕ → Finset ℕ), R⊆Ioc (L^150/2) (L^150) →
      (∀ r ∈ R, S r⊆Ioc (L^90/2) (L^90)) → (∀ r ∈ R, ∀ s ∈ S r, (r*s).Coprime 2) →
      ∀ w : ℕ → ℕ → ℂ, (∀ r ∈ R, ∀ s ∈ S r, ‖w r s‖≤1) →
      ∀ f g : ℕ → ℂ, SieveCoefficient f → SieveCoefficient g →
      ∀ (m : ℕ) [NeZero m], ∀ h : ZMod m → ℂ, (∑ k : ZMod m, ‖h k‖^2)≤(L:ℝ)^600 →
      ∀ η : ℝ, 0<η →
      let F := fun b : ZMod m => productShiftedBlock X T V R S w f g ((b.val:ℝ)/m)
      (((univ : Finset (ZMod m)).filter (fun n => η*(L:ℝ)^600 <
        ‖PrimeFourier.band (centralBand m (L^600)) F h n‖)).card:ℝ)
        ≤ C*(2+Real.log (T+1:ℕ))^2*(L:ℝ)^598/η^2 := by
  obtain ⟨C,hC,hb⟩ := asymmetric_product_bound
  refine ⟨C^2,sq_pos_of_pos hC,?_⟩
  intro L X T V hL hT hV R S hR hS ho w hw f g hf hg m _ h hh η hη
  let F := fun b : ZMod m => productShiftedBlock X T V R S w f g ((b.val:ℝ)/m)
  let N : ℝ := ((L^600:ℕ):ℝ)
  let B := centralBand m (L^600)
  let H := 2+Real.log (T+1:ℕ)
  let E := (univ : Finset (ZMod m)).filter (fun n => η*N < ‖PrimeFourier.band B F h n‖)
  have h0 : (0:ℝ)<L := by exact_mod_cast (by omega : 0<L)
  have hN : (0:ℝ)<N := by
    dsimp only [N]
    exact Nat.cast_pos.mpr (pow_pos ((by decide : 0<2).trans_le hL) 600)
  have hbounds (b : ZMod m) (hb' : b∈B) : ‖F b‖ ≤ H*(C*(L:ℝ)^599) := by
    obtain ⟨a,q,hcop,hq,ha⟩ := (mem_filter.mp hb').2
    have he : ((L^600:ℕ):ℝ)^(1/3:ℝ)=(L:ℝ)^200 := by
      rw [Nat.cast_pow,←Real.rpow_natCast (L:ℝ) 600,←Real.rpow_mul h0.le]
      norm_num
    dsimp only [DyadicScale] at hq
    rw [he] at hq
    exact hb L X T V q hL hT hV (by exact_mod_cast hq.1) (by exact_mod_cast hq.2)
      _ a hcop ha R S hR hS ho w hw f g hf hg
  have hh' : (∑ k : ZMod m, ‖h k‖^2)≤N := by simpa only [N,Nat.cast_pow] using hh
  have hbnd := band_exception_mass B F h N _ η hN.le hη hbounds hh'
  have hedge : ((univ : Finset (ZMod m)).filter (fun n => η*(L:ℝ)^600<‖PrimeFourier.band B F h n‖))=E := by
    simp only [E,N,Nat.cast_pow]
  change (((univ : Finset (ZMod m)).filter (fun n => η*(L:ℝ)^600<‖PrimeFourier.band B F h n‖)).card:ℝ) ≤ C^2*H^2*(L:ℝ)^598/η^2
  rw [hedge]
  apply (le_div_iff₀ (sq_pos_of_pos hη)).mpr
  apply le_of_mul_le_mul_right (a:=N^2) _ (sq_pos_of_pos hN)
  calc (E.card:ℝ)*η^2*N^2 = (E.card:ℝ)*(η*N)^2 := by ring
       _ ≤ (H*(C*(L:ℝ)^599))^2*N := hbnd
       _ = _ := by simp only [N,Nat.cast_pow]; ring

private theorem factor_list_crossing (z K : ℕ) (l : List ℕ) (hz : ∀ p ∈ l, p ≤ z)
    (a : ℕ) (h : K ≤ a*l.prod) :
    ∃ r s : ℕ, r*s=a*l.prod ∧ a∣r ∧ K ≤ r ∧ r ≤ max a (K*z) := by
  induction l generalizing a with
  | nil =>
    simp only [List.prod_nil,mul_one] at *
    exact ⟨a,1,mul_one _,dvd_rfl,h,le_max_left ..⟩
  | cons p l ih =>
    by_cases ha : K ≤ a
    · exact ⟨a,(p::l).prod,rfl,dvd_rfl,ha,le_max_left ..⟩
    · have h' : K ≤ (a*p)*l.prod := by simpa only [List.prod_cons,mul_assoc] using h
      obtain ⟨r,s,he,hd,hlo,hhi⟩ := ih (fun u hu => hz u (List.mem_cons_of_mem p hu)) (a*p) h'
      exact ⟨r,s,by simpa only [List.prod_cons,mul_assoc] using he,
        (dvd_mul_right a p).trans hd,hlo,hhi.trans (max_le
          ((Nat.mul_le_mul (le_of_not_ge ha) (hz p List.mem_cons_self)).trans (le_max_right ..)) (le_max_right ..))⟩

/-- A sieve divisor supported on the primorial, together with its possibly
larger medium-prime factor m, splits at any prescribed threshold. -/
theorem rosser_modulus_split {z K m d : ℕ} (hd : d∣primorial z) (hsize : K ≤ m*d) :
    ∃ r s : ℕ, r*s=m*d ∧ m∣r ∧ K ≤ r ∧ r ≤ max m (K*z) := by
  have hd0 : d≠0 := (Nat.pos_of_dvd_of_pos hd (primorial_pos z)).ne'
  have hp (p : ℕ) (hp : p∈d.primeFactorsList) : p ≤ z := by
    have hp' := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp
    exact (Nat.prime_of_mem_primeFactors hp').dvd_primorial_iff.mp ((Nat.dvd_of_mem_primeFactors hp').trans hd)
  simpa only [Nat.prod_primeFactorsList hd0] using factor_list_crossing z K d.primeFactorsList hp m
    (by simpa only [Nat.prod_primeFactorsList hd0] using hsize)

set_option maxRecDepth 4096 in
/-- Across the Type II short-side range X to the one third through the square
root of X, every actual long divisor m d admits an outer factor r and inner
factor s. Both dispersion lengths have slack even if the short side is
smaller than the whole modulus. Here X has scale L to the 600. -/
theorem rosser_gap_modulus_split (L z m d T V : ℕ) (hL : 2 ≤ L) (hd : d∣primorial z)
    (hz : z ≤ L^100) (hm : m ≤ L^192) (hdlo : L^240 ≤ 4*(m*d)) (hdhi : m*d ≤ 2*L^240)
    (hvlo : L^200 ≤ V) (hvhi : V ≤ 2*L^300) (harea : L^600 ≤ 2*(T*V)) :
    ∃ r s : ℕ, r*s=m*d ∧ m∣r ∧ V ≤ r*L^108 ∧ r*L^6 ≤ V ∧ r*s^2*L^6 ≤ T := by
  let K := V/L^108+1
  have hL0 := (by decide : 0<2).trans_le hL
  have hL1 := (by decide : 1 ≤ 2).trans hL
  have hpow (a b : ℕ) (h : a ≤ b) : L^a ≤ L^b := pow_le_pow_right₀ hL1 h
  have hKlo : V ≤ K*L^108 := by
    rw [mul_comm K]
    exact (Nat.lt_mul_div_succ V (pow_pos hL0 108)).le
  have hKhi : K*L^108 ≤ 2*V := calc
    _ = V/L^108*L^108+L^108 := by dsimp only [K]; ring
    _ ≤ V+V := Nat.add_le_add (Nat.div_mul_le_self ..) ((hpow 108 200 (by decide)).trans hvlo)
    _ = _ := by ring
  have hK' : V/L^108 ≤ 2*L^192 := Nat.le_of_mul_le_mul_right (calc
    V/L^108*L^108 ≤ V := Nat.div_mul_le_self ..
    _ ≤ 2*L^300 := hvhi
    _ = (2*L^192)*L^108 := by ring) (pow_pos hL0 108)
  have hconst : 12 ≤ L^48 := (by decide : 12 ≤ 2^4).trans ((Nat.pow_le_pow_left hL 4).trans (hpow 4 48 (by decide)))
  have hsize : K ≤ m*d := by
    have hcomp : 4*K ≤ L^240 := calc
      _ ≤ 12*L^192 := by dsimp [K]; have := pow_pos hL0 192; omega
      _ ≤ L^48*L^192 := Nat.mul_le_mul_right _ hconst
      _ = _ := by ring
    omega
  obtain ⟨r,s,he,hdv,hr₁,hr₂⟩ := rosser_modulus_split hd hsize
  have hr : 0<r := (Nat.succ_pos _).trans_le hr₁
  have hcap : K*z*L^6 ≤ V := by
    have hcf : 2*L^106 ≤ L^108 := calc
      _ ≤ L^2*L^106 := Nat.mul_le_mul_right _ (hL.trans (by simpa only [pow_one] using hpow 1 2 (by decide)))
      _ = _ := by ring
    have h : 2*(K*z*L^6) ≤ K*L^108 := calc
      _ ≤ 2*(K*L^100*L^6) := by gcongr
      _ = K*(2*L^106) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcf
    omega
  have hu : r*L^6 ≤ V := by
    rcases le_max_iff.mp hr₂ with h | h
    · exact (Nat.mul_le_mul_right _ (h.trans hm)).trans ((by ring : L^192*L^6=L^198).le.trans ((hpow _ _ (by decide)).trans hvlo))
    · exact (Nat.mul_le_mul_right _ h).trans hcap
  have h₈ : 8 ≤ L^6 := (by decide : 8 ≤ 2^6).trans (Nat.pow_le_pow_left hL 6)
  have hlarge : (m*d)^2*L^6 ≤ T*K := by
    apply Nat.le_of_mul_le_mul_right (c:=L^108) _ (pow_pos hL0 108)
    have hle : 2*((m*d)^2*L^6*L^108) ≤ L^600 := calc
      _ ≤ 2*((2*L^240)^2*L^6*L^108) := by gcongr
      _ = 8*L^594 := by ring
      _ ≤ L^6*L^594 := Nat.mul_le_mul_right _ h₈
      _ = _ := by ring
    have hle' := hle.trans (harea.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left T hKlo)))
    rw [←Nat.mul_assoc T K] at hle'
    omega
  refine ⟨r,s,he,hdv,hKlo.trans (Nat.mul_le_mul_right _ hr₁),hu,?_⟩
  apply Nat.le_of_mul_le_mul_left (c:=r) _ hr
  calc r*(r*s^2*L^6) = (m*d)^2*L^6 := by rw [←he]; ring
       _ ≤ T*r := hlarge.trans (Nat.mul_le_mul_left T hr₁)
       _ = _ := Nat.mul_comm ..

end SwitchedArcs

namespace ConductorArcs
open Finset OAI.LargePrimeGaps

private def primeMass (F : (d : ℕ) → DirichletCharacter ℂ d → ℝ) (d : ℕ) : ℝ :=
  ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive, F d ψ

private theorem primeMass_nonneg (F : (d : ℕ) → DirichletCharacter ℂ d → ℝ)
    (hF : ∀ d ψ, 0 ≤ F d ψ) (d : ℕ) : 0 ≤ primeMass F d :=
  sum_nonneg (fun ψ _ => hF d ψ)

private theorem primitive_band (Q R : ℕ) (F : (d : ℕ) → DirichletCharacter ℂ d → ℝ)
    (hF : ∀ d ψ, 0 ≤ F d ψ) :
    (R:ℝ)*(∑ d ∈ Ioc R Q, primeMass F d / d.totient) ≤
      primitiveCharacterMean Q (fun d ψ => F (d.val+1) ψ) := by
  have hset : (Icc 1 Q).filter (fun d => R<d) = Ioc R Q := by
    ext d
    simp only [mem_filter,mem_Icc,mem_Ioc]
    omega
  rw [←hset,sum_filter,sum_Icc_one_eq_sum_fin,mul_sum]
  apply sum_le_sum
  intro q _
  let d := q.val+1
  change (R:ℝ)*(if R<d then primeMass F d/d.totient else 0) ≤
    (d:ℝ)/d.totient * primeMass F d
  by_cases h : R < d
  · rw [ite_eq_left h]
    have hd : (R:ℝ) ≤ d := by exact_mod_cast h.le
    calc
      _ ≤ (d:ℝ)*(primeMass F d/d.totient) :=
        mul_le_mul_of_nonneg_right hd (div_nonneg (primeMass_nonneg F hF d) (Nat.cast_nonneg _))
      _ = _ := by ring
  · simp only [ite_eq_right h,mul_zero]
    exact mul_nonneg (by positivity) (primeMass_nonneg F hF d)

private def coprimeMask {M : ℕ} (k : ℕ) (a : Fin M → ℂ) : Fin M → ℂ :=
  sequenceMask (fun i => i.val.Coprime k) a

private theorem reduce_value {q : ℕ} (χ : DirichletCharacter ℂ q) (i : ℕ) :
    χ (i:ZMod q) =
      if i.Coprime (q/χ.conductor) then χ.primitiveCharacter (i:ZMod χ.conductor) else 0 := by
  have hprod := Nat.mul_div_cancel' χ.conductor_dvd_level
  have hcop : i.Coprime q ↔ i.Coprime χ.conductor ∧ i.Coprime (q/χ.conductor) := by
    rw [←Nat.coprime_mul_iff_right,hprod]
  by_cases h : i.Coprime q
  · rw [ite_eq_left ((hcop.mp h).2)]
    simpa only [Int.cast_natCast] using (χ.primitiveCharacter_apply_of_isCoprime h.isCoprime).symm
  · rw [χ.map_nonunit (fun hi => h ((ZMod.isUnit_iff_coprime i q).mp hi))]
    split_ifs with hk
    · exact (χ.primitiveCharacter.map_nonunit (fun hi => h (hcop.mpr ⟨(ZMod.isUnit_iff_coprime ..).mp hi,hk⟩))).symm
    · rfl

private theorem reduce_triangle {M N q : ℕ} (a : Fin M → ℂ) (b : Fin N → ℂ)
    (t : Fin M → ℕ) (χ : DirichletCharacter ℂ q) :
    triangularCharacterSum a b t χ = triangularCharacterSum (coprimeMask (q/χ.conductor) a)
      (coprimeMask (q/χ.conductor) b) t χ.primitiveCharacter := by
  unfold triangularCharacterSum
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  rw [reduce_value χ m.val,reduce_value χ n.val]
  by_cases hm : m.val.Coprime (q/χ.conductor) <;> by_cases hn : n.val.Coprime (q/χ.conductor) <;>
    simp [coprimeMask,sequenceMask,hm,hn]

private def maskedTriMass {M N : ℕ} (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ)
    (k d : ℕ) : ℝ :=
  primeMass (fun _ ψ => ‖triangularCharacterSum (coprimeMask k a) (coprimeMask k b) t ψ‖) d

private theorem maskedTriMass_nonneg {M N : ℕ} (a : Fin M → ℂ) (b : Fin N → ℂ)
    (t : Fin M → ℕ) (k d : ℕ) : 0 ≤ maskedTriMass a b t k d :=
  primeMass_nonneg _ (fun _ _ => norm_nonneg _) _

private theorem induced_band {M N q : ℕ} (hq : 0 < q) (R : ℕ)
    (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => χ.conductor ∈ Ioc R (2*R)), ‖triangularCharacterSum a b t χ‖) ≤
      ∑ d ∈ q.divisors.filter (fun d => d ∈ Ioc R (2*R)), maskedTriMass a b t (q/d) d := by
  let S := (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor ∈ Ioc R (2*R))
  let I := q.divisors.filter (fun d => d ∈ Ioc R (2*R))
  let V := I.sigma (fun d => (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive)
  let f : DirichletCharacter ℂ q → Sigma (DirichletCharacter ℂ) := fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
  let g : Sigma (DirichletCharacter ℂ) → DirichletCharacter ℂ q :=
    fun x => if h : x.1 ∣ q then DirichletCharacter.changeLevel h x.2 else 1
  have hleft (χ : DirichletCharacter ℂ q) : g (f χ) = χ := by
    dsimp [f,g]
    rw [dite_eq_left χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
  let v := fun x : Sigma (DirichletCharacter ℂ) =>
    ‖triangularCharacterSum (coprimeMask (q/x.1) a) (coprimeMask (q/x.1) b) t x.2‖
  have hh (χ : DirichletCharacter ℂ q) : ‖triangularCharacterSum a b t χ‖ = v (f χ) :=
    congrArg norm (reduce_triangle a b t χ)
  have hinj : Function.Injective f := (show Function.LeftInverse g f from hleft).injective
  change (∑ χ ∈ S, ‖triangularCharacterSum a b t χ‖) ≤ _
  calc
    _ = ∑ x ∈ S.image f, v x := by rw [sum_image hinj.injOn]; exact sum_congr rfl (fun χ _ => hh χ)
    _ ≤ ∑ x ∈ V, v x := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
      apply image_subset_iff.mpr
      intro χ hχ
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,hq.ne'⟩,
        (mem_filter.mp hχ).2⟩,mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩⟩
    _ = _ := by rw [show V = I.sigma _ from rfl,sum_sigma]; rfl

private theorem regroup_moduli (Q R : ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ k d, 0 ≤ F k d) :
    (∑ q ∈ Icc 1 Q, (∑ d ∈ q.divisors.filter (fun d => d ∈ Ioc R (2*R)), F (q/d) d)/q.totient) ≤
      ∑ k ∈ Icc 1 Q, (1/(k.totient:ℝ)) * (∑ d ∈ Ioc R (2*R), F k d/d.totient) := by
  let S := (Icc 1 Q).sigma fun q => q.divisors.filter (fun d => d ∈ Ioc R (2*R))
  let V := (Icc 1 Q) ×ˢ Ioc R (2*R)
  let e : ((q : ℕ) × ℕ) → ℕ × ℕ := fun x => (x.1/x.2,x.2)
  let f := fun x : ℕ × ℕ => (1/(x.1.totient:ℝ))*(F x.1 x.2/x.2.totient)
  have hinj : Set.InjOn e S := by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨_,hd⟩ := mem_sigma.mp hx
    obtain ⟨_,hd'⟩ := mem_sigma.mp hy
    have hdq := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    have hdq' := (Nat.mem_divisors.mp (mem_filter.mp hd').1).1
    obtain ⟨hk,hdd⟩ := Prod.mk.inj he
    dsimp only at hk hdd
    subst d'
    change d ∣ q at hdq
    change d ∣ q' at hdq'
    have hqq : q=q' := by calc
      q = (q/d)*d := (Nat.div_mul_cancel hdq).symm
      _ = (q'/d)*d := by rw [hk]
      _ = q' := Nat.div_mul_cancel hdq'
    subst q'
    rfl
  have hV : S.image e ⊆ V := by
    apply image_subset_iff.mpr
    rintro ⟨q,d⟩ hx
    obtain ⟨hq,hd⟩ := mem_sigma.mp hx
    obtain ⟨hq1,hqQ⟩ := mem_Icc.mp hq
    obtain ⟨hdq,hR⟩ := mem_filter.mp hd
    have hd0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdq).1 hq1
    have hdle := Nat.le_of_dvd hq1 (Nat.mem_divisors.mp hdq).1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos hdle hd0,(Nat.div_le_self _ _).trans hqQ⟩,hR⟩
  calc
    _ ≤ ∑ x ∈ S, f (e x) := by
      dsimp only [S]
      rw [sum_sigma]
      apply sum_le_sum
      intro q hq
      rw [sum_div]
      apply sum_le_sum
      intro d hd
      have hq0 := (mem_Icc.mp hq).1
      have hdq := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
      have hd0 := Nat.pos_of_dvd_of_pos hdq hq0
      have hk0 := Nat.div_pos (Nat.le_of_dvd hq0 hdq) hd0
      have hphi := Nat.totient_super_multiplicative d (q/d)
      rw [Nat.mul_div_cancel' hdq] at hphi
      calc
        _ ≤ F (q/d) d / ((d.totient:ℝ)*(q/d).totient) :=
          div_le_div_of_nonneg_left (hF _ _) (mul_pos (by exact_mod_cast Nat.totient_pos.mpr hd0)
            (by exact_mod_cast Nat.totient_pos.mpr hk0)) (by exact_mod_cast hphi)
        _ = _ := by dsimp [f,e]; ring
    _ = ∑ x ∈ S.image e, f x := (sum_image hinj).symm
    _ ≤ ∑ x ∈ V, f x := sum_le_sum_of_subset_of_nonneg hV (fun x _ _ =>
        mul_nonneg (by positivity) (div_nonneg (hF _ _) (Nat.cast_nonneg _)))
    _ = _ := by simp only [V,sum_product,f,mul_sum]

/-- The large-conductor contribution is averaged over all moduli, with the exact
imprimitive character and the variable cutoff in each row. -/
theorem long_modulus_character_band (Q R M N j : ℕ) (hR : 0 < R) (hj : N ≤ 2^j)
    (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ) :
    (∑ q ∈ Icc 1 Q, (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => χ.conductor ∈ Ioc R (2*R)), ‖triangularCharacterSum a b t χ‖)/q.totient) ≤
      (harmonic Q:ℝ)^2*(((j:ℝ)+1)*sieveBilinearConstant (2*R) M N*sequenceSize a*sequenceSize b/(R:ℝ)) := by
  let C := ((j:ℝ)+1)*sieveBilinearConstant (2*R) M N*sequenceSize a*sequenceSize b/(R:ℝ)
  have hC : 0 ≤ C := by
    dsimp only [C]
    have hs := sieveBilinearConstant_nonneg (2*R) M N
    have ha := sequenceSize_nonneg a
    have hb := sequenceSize_nonneg b
    positivity
  have hb (k : ℕ) : (∑ d ∈ Ioc R (2*R), maskedTriMass a b t k d/d.totient) ≤ C := by
    have h := primitive_band (2*R) R (fun _ ψ => ‖triangularCharacterSum (coprimeMask k a) (coprimeMask k b) t ψ‖)
      (fun _ _ => norm_nonneg _)
    have hbnd := triangular_primitive_mean_le (2*R) M N j hj (coprimeMask k a) (coprimeMask k b) t
    apply (le_div_iff₀ (by exact_mod_cast hR : (0:ℝ)<R)).mpr
    rw [mul_comm]
    apply (h.trans hbnd).trans
    apply mul_le_mul (mul_le_mul_of_nonneg_left (sequenceMask_size_le _ _) (by
      exact mul_nonneg (by positivity) (sieveBilinearConstant_nonneg ..))) (sequenceMask_size_le _ _)
      (sequenceSize_nonneg _) (by
        exact mul_nonneg (mul_nonneg (by positivity) (sieveBilinearConstant_nonneg ..)) (sequenceSize_nonneg _))
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (∑ d ∈ q.divisors.filter (fun d => d ∈ Ioc R (2*R)), maskedTriMass a b t (q/d) d)/q.totient := by
      apply sum_le_sum
      intro q hq
      exact div_le_div_of_nonneg_right (induced_band (mem_Icc.mp hq).1 R a b t) (Nat.cast_nonneg _)
    _ ≤ _ := regroup_moduli Q R _ (maskedTriMass_nonneg a b t)
    _ ≤ ∑ k ∈ Icc 1 Q, (1/(k.totient:ℝ))*C :=
      sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hb k) (by positivity))
    _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right (sum_totient_reciprocal_le Q) hC

open SwitchedArcs

private theorem fin_cutoff {M : ℕ} (s : Finset ℕ) (hs : s ⊆ range M) (f : ℕ → ℂ) :
    (∑ n : Fin M, if n.val ∈ s then f n.val else 0) = ∑ n ∈ s, f n := by
  rw [Fin.sum_univ_eq_sum_range (fun n => if n ∈ s then f n else 0),←sum_filter]
  congr 1
  ext n
  exact (mem_filter).trans ⟨And.right,fun hn => ⟨hs hn,hn⟩⟩

private def twistSeq {s : ℕ} (ψ : DirichletCharacter ℂ s) (B : Finset ℕ) (M : ℕ) : Fin M → ℂ :=
  fun n => if n.val ∈ B then ψ (n.val:ZMod s) else 0

private theorem twistSize {s : ℕ} (ψ : DirichletCharacter ℂ s) (B : Finset ℕ) (M : ℕ) :
    sequenceSize (twistSeq ψ B M) ≤ Real.sqrt M := by
  apply (sequenceSize_le_of_norm_le _ zero_le_one (fun n => ?_)).trans_eq (mul_one _)
  by_cases hn : n.val ∈ B
  · simpa only [twistSeq,ite_eq_left hn] using ψ.norm_le_one (n.val:ZMod s)
  · simp [twistSeq,hn]

private theorem triangle_interval {s q : ℕ} (ψ : DirichletCharacter ℂ s) (χ : DirichletCharacter ℂ q)
    (X lo hi y L U V W : ℕ) :
    let S := (Icc V W).filter (primePair lo hi y)
    let P := (Icc L U).filter Nat.Prime
    let a := twistSeq ψ S (W+1)
    let b := twistSeq ψ P (U+1)
    let t := fun n : Fin (W+1) => X/n.val+1
    (∑ k ∈ tripleValues X lo hi y L U V W, ψ (k:ZMod s)*χ (k:ZMod q)) =
      triangularCharacterSum a b t χ -
      triangularCharacterSum a b (fun n => min (t n) (largerFactor n.val)) χ := by
  let S := (Icc V W).filter (primePair lo hi y)
  let P := (Icc L U).filter Nat.Prime
  let G := fun n c : ℕ => ψ ((c*n:ℕ):ZMod s)*χ ((c*n:ℕ):ZMod q)
  let H := fun n c : ℕ => if largerFactor n ≤ c ∧ c*n ≤ X then G n c else 0
  have hs : S ⊆ range (W+1) := fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hn).1).2)
  have hp : P ⊆ range (U+1) := fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hn).1).2)
  have hsum : (∑ k ∈ tripleValues X lo hi y L U V W, ψ (k:ZMod s)*χ (k:ZMod q)) =
      ∑ n ∈ S, ∑ c ∈ P, H n c := by
    rw [tripleValues,sum_image (tripleRows_prod_injective ..),tripleRows,sum_filter,sum_product,sum_comm]
    apply sum_congr rfl
    intro n _
    rw [show P = (Icc L U).filter Nat.Prime from rfl,sum_filter]
    apply sum_congr rfl
    intro c _
    by_cases hc : c.Prime <;> simp [H,G,hc]
  rw [hsum]
  dsimp only
  rw [←fin_cutoff S hs (fun n => ∑ c ∈ P, H n c)]
  unfold triangularCharacterSum
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  by_cases hn : n.val ∈ S
  · rw [ite_eq_left hn,←fin_cutoff P hp (H n.val),←sum_sub_distrib]
    have hm := (mem_filter.mp hn).2
    have hn0 : 0<n.val := by
      obtain ⟨ha,hb,_⟩ := hm
      rw [←Nat.mul_div_cancel' (Nat.minFac_dvd n.val)]
      exact Nat.mul_pos ha.pos hb.pos
    apply sum_congr rfl
    intro c _
    change (if c.val ∈ P then H n.val c.val else 0) =
      (if c.val < X/n.val+1 then twistSeq ψ S _ n * twistSeq ψ P _ c * χ (n.val:ZMod q)*χ (c.val:ZMod q) else 0) -
      (if c.val < min (X/n.val+1) (largerFactor n.val) then twistSeq ψ S _ n * twistSeq ψ P _ c * χ (n.val:ZMod q)*χ (c.val:ZMod q) else 0)
    have hdiv : c.val*n.val ≤ X ↔ c.val < X/n.val+1 :=
      (Nat.le_div_iff_mul_le hn0).symm.trans (by omega)
    have hG : G n.val c.val =
        ψ (n.val:ZMod s)*ψ (c.val:ZMod s)*χ (n.val:ZMod q)*χ (c.val:ZMod q) := by
      simp only [G,Nat.cast_mul,map_mul]
      ring
    have hlt : c.val < largerFactor n.val ↔ ¬largerFactor n.val ≤ c.val := by omega
    by_cases hc : c.val ∈ P <;> by_cases ht : c.val < X/n.val+1 <;> by_cases hl : largerFactor n.val ≤ c.val <;>
      simp only [H,hdiv,hG,twistSeq,lt_min_iff,hlt,hn,hc,ht,hl,ite_true,ite_false,
        and_self,and_false,and_true,not_true_eq_false,not_false_eq_true,
        zero_mul,mul_zero,sub_self,sub_zero]
  · rw [ite_eq_right hn,←sum_sub_distrib]
    symm
    apply sum_eq_zero
    intro c _
    change (if _ then twistSeq ψ S _ n * _ * _ * _ else 0) -
      (if _ then twistSeq ψ S _ n * _ * _ * _ else 0) = 0
    simp [twistSeq,hn]

/-- High-conductor terms for all moduli through Q and the genuine switched
triples, including a fixed Dirichlet twist of any level. -/
theorem triple_major_high_conductors (Q R j X lo hi y L U V W : ℕ) (hR : 0 < R) (hj : U+1 ≤ 2^j)
    {s : ℕ} (ψ : DirichletCharacter ℂ s) :
    (∑ q ∈ Icc 1 Q, (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => χ.conductor ∈ Ioc R (2*R)),
        ‖∑ k ∈ tripleValues X lo hi y L U V W, ψ (k:ZMod s)*χ (k:ZMod q)‖)/q.totient) ≤
        2*(harmonic Q:ℝ)^2*(((j:ℝ)+1)*sieveBilinearConstant (2*R) (W+1) (U+1)*
          Real.sqrt (W+1:ℕ)*Real.sqrt (U+1:ℕ)/(R:ℝ)) := by
  let S := (Icc V W).filter (primePair lo hi y)
  let P := (Icc L U).filter Nat.Prime
  let a := twistSeq ψ S (W+1)
  let b := twistSeq ψ P (U+1)
  let t := fun n : Fin (W+1) => X/n.val+1
  let v := fun n : Fin (W+1) => min (t n) (largerFactor n.val)
  let T := fun (h : Fin (W+1) → ℕ) (q : ℕ) (χ : DirichletCharacter ℂ q) => ‖triangularCharacterSum a b h χ‖
  let band := fun q : ℕ => (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor ∈ Ioc R (2*R))
  have hpt (q : ℕ) (χ : DirichletCharacter ℂ q) :
      ‖∑ k ∈ tripleValues X lo hi y L U V W, ψ (k:ZMod s)*χ (k:ZMod q)‖ ≤ T t q χ + T v q χ := by
    rw [triangle_interval]
    exact norm_sub_le ..
  have hsum := add_le_add (long_modulus_character_band Q R _ _ j hR hj a b t)
    (long_modulus_character_band Q R _ _ j hR hj a b v)
  have ha := twistSize ψ S (W+1)
  have hb := twistSize ψ P (U+1)
  have hb0 := sequenceSize_nonneg b
  have hf := sieveBilinearConstant_nonneg (2*R) (W+1) (U+1)
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (∑ χ ∈ band q, (T t q χ + T v q χ))/q.totient :=
      sum_le_sum (fun q _ => div_le_div_of_nonneg_right (sum_le_sum (fun χ _ => hpt q χ)) (Nat.cast_nonneg _))
    _ = (∑ q ∈ Icc 1 Q, (∑ χ ∈ band q, T t q χ)/q.totient) +
        ∑ q ∈ Icc 1 Q, (∑ χ ∈ band q, T v q χ)/q.totient := by simp only [sum_add_distrib,add_div]
    _ ≤ _ := hsum
    _ ≤ _ := by
      rw [←two_mul,mul_assoc (2:ℝ)]
      gcongr

/-- After division by the conductor radius the three terms are respectively
controlled by its lower cutoff, the two factor lengths, and its upper cutoff. -/
private theorem conductor_sieve_size {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 < Y)
    (R M N : ℕ) (hR : 0 < R) (hMN : (M:ℝ)*N ≤ 4*X)
    (hM : (M:ℝ)*Y^2 ≤ 4*X) (hN : (N:ℝ)*Y^2 ≤ 4*X)
    (hr : Y ≤ R) (hQ : (R:ℝ)*Y ≤ Real.sqrt X) :
    sieveBilinearConstant (2*R) M N*Real.sqrt M*Real.sqrt N/(R:ℝ) ≤
      (4+16*Real.sqrt (harmonic ((2*R)^2):ℝ)+8*(harmonic ((2*R)^2):ℝ))*X/Y := by
  let H := (harmonic ((2*R)^2):ℝ)
  have hH : 0 ≤ H := OAI.Problem337.DivisorSquareMean.real_harmonic_nonneg _
  have hRr : (0:ℝ)<R := by exact_mod_cast hR
  have hs := sqrt_bilinear_hyperbolic_bound (m:=(M:ℝ)) (n:=(N:ℝ)) (x:=X) (t:=Y^2)
    (z:=((2*R:ℕ):ℝ)^2*H) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hX (by positivity)
    (by positivity) hMN hM hN
  rw [Real.sqrt_sq hY.le,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at hs
  have hc : (R:ℝ)*Real.sqrt X ≤ X/Y := (le_div_iff₀ hY).mpr (by
    calc
      _ = ((R:ℝ)*Y)*Real.sqrt X := by ring
      _ ≤ Real.sqrt X*Real.sqrt X := mul_le_mul_of_nonneg_right hQ (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt hX)
  have hXR : X/(R:ℝ) ≤ X/Y := div_le_div_of_nonneg_left hX hY hr
  apply (div_le_div_of_nonneg_right hs hRr.le).trans
  change _ ≤ (4+16*Real.sqrt H+8*H)*X/Y
  push_cast
  calc
    _ = 4*(X/(R:ℝ)) + 16*Real.sqrt H*(X/Y) + 8*H*((R:ℝ)*Real.sqrt X) := by field_simp; ring
    _ ≤ 4*(X/Y) + 16*Real.sqrt H*(X/Y) + 8*H*(X/Y) := by gcongr
    _ = _ := by ring

theorem triple_major_high_saving (Q R j X lo hi y L U V W : ℕ) (hR : 0 < R) (hj : U+1 ≤ 2^j)
    (Y : ℝ) (hY : 0 < Y) (hMN : ((W+1:ℕ):ℝ)*((U+1:ℕ):ℝ) ≤ 4*X)
    (hM : ((W+1:ℕ):ℝ)*Y^2 ≤ 4*X) (hN : ((U+1:ℕ):ℝ)*Y^2 ≤ 4*X)
    (hr : Y ≤ R) (hQ : (R:ℝ)*Y ≤ Real.sqrt X) {s : ℕ} (ψ : DirichletCharacter ℂ s) :
    (∑ q ∈ Icc 1 Q, (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => χ.conductor ∈ Ioc R (2*R)),
        ‖∑ k ∈ tripleValues X lo hi y L U V W, ψ (k:ZMod s)*χ (k:ZMod q)‖)/q.totient) ≤
      2*(harmonic Q:ℝ)^2*((j:ℝ)+1)*
      ((4+16*Real.sqrt (harmonic ((2*R)^2):ℝ)+8*(harmonic ((2*R)^2):ℝ))*(X:ℝ)/Y) := by
  apply (triple_major_high_conductors Q R j X lo hi y L U V W hR hj ψ).trans
  have hh := conductor_sieve_size (Nat.cast_nonneg X) hY R (W+1) (U+1) hR hMN hM hN hr hQ
  convert mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*(harmonic Q:ℝ)^2*((j:ℝ)+1)) using 1
  ring

def residueProjection {d : ℕ} (B : Finset (DirichletCharacter ℂ d)) (r k : ℕ) : ℂ :=
  (d.totient:ℂ)⁻¹*∑ χ ∈ B, χ ((r:ZMod d)⁻¹)*χ (k:ZMod d)

theorem full_residue_projection {d : ℕ} (hd : 0 < d) (r k : ℕ) (hr : r.Coprime d) :
    residueProjection (univ : Finset (DirichletCharacter ℂ d)) r k =
      if Nat.ModEq d r k then 1 else 0 := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [residueProjection,DirichletCharacter.sum_char_inv_mul_char_eq ℂ ((ZMod.isUnit_iff_coprime ..).mpr hr)]
  have he := @ZMod.natCast_eq_natCast_iff r k d
  have hφ : (d.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
  by_cases h : Nat.ModEq d r k
  · simp [he.mpr h,h,hφ]
  · have hne : (r:ZMod d) ≠ (k:ZMod d) := fun e => h (he.mp e)
    rw [ite_eq_right hne,ite_eq_right h,mul_zero]

def largeConductorWeight (Q R r k : ℕ) (w : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Icc 1 Q, w d * residueProjection ((univ : Finset (DirichletCharacter ℂ d)).filter
    (fun χ => χ.conductor ∈ Ioc R (2*R))) r k

private theorem project_sum_le {s : ℕ} (ψ : DirichletCharacter ℂ s) (A : Finset ℕ) (Q R r : ℕ)
    (w : ℕ → ℂ) (hw : ∀ d ∈ Icc 1 Q, ‖w d‖ ≤ 1) :
    ‖∑ k ∈ A, ψ (k:ZMod s)*largeConductorWeight Q R r k w‖ ≤
      ∑ d ∈ Icc 1 Q, (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter
        (fun χ => χ.conductor ∈ Ioc R (2*R)), ‖∑ k ∈ A, ψ (k:ZMod s)*χ (k:ZMod d)‖)/d.totient := by
  let B := fun d : ℕ => (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.conductor ∈ Ioc R (2*R))
  let F := fun (d : ℕ) (χ : DirichletCharacter ℂ d) => ∑ k ∈ A, ψ (k:ZMod s)*χ (k:ZMod d)
  have he : (∑ k ∈ A, ψ (k:ZMod s)*largeConductorWeight Q R r k w) =
      ∑ d ∈ Icc 1 Q, w d*(d.totient:ℂ)⁻¹*∑ χ ∈ B d, χ ((r:ZMod d)⁻¹)*F d χ := by
    simp only [largeConductorWeight,residueProjection,F,B,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
    apply sum_congr rfl
    intro χ _
    apply sum_congr rfl
    intro k _
    ring
  rw [he]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro d hd
  simp only [norm_mul,norm_inv,Complex.norm_natCast]
  rw [div_eq_inv_mul]
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw d hd) (inv_nonneg.mpr (Nat.cast_nonneg d.totient : (0:ℝ) ≤ _))
  · apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro χ _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one ..)

private theorem triple_prefix (T X lo hi y L U V W : ℕ) (hTX : T ≤ X) :
    (tripleValues X lo hi y L U V W).filter (fun k => k ≤ T) = tripleValues T lo hi y L U V W := by
  ext k
  constructor
  · intro h
    obtain ⟨hk,ht⟩ := mem_filter.mp h
    obtain ⟨e,he,rfl⟩ := mem_image.mp hk
    obtain ⟨hp,hc,hbc,_⟩ := mem_filter.mp he
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨hp,hc,hbc,ht⟩,rfl⟩
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hc,hbc,ht⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_image.mpr ⟨e,mem_filter.mpr ⟨hp,hc,hbc,ht.trans hTX⟩,rfl⟩,ht⟩

private theorem phase_partial_sums {X : ℕ} (θ : ℝ) (g : ℕ → ℂ) {C : ℝ}
    (hg : ∀ T ≤ X, ‖∑ k ∈ range (T+1), g k‖ ≤ C) :
    ‖∑ k ∈ range (X+1), OAI.Problem337.RealPhase.phase (θ*k)*g k‖ ≤
      (1+2*Real.pi*|θ| *X)*C := by
  let f := fun k : ℕ => OAI.Problem337.RealPhase.phase (θ*k)
  have hdiff (k : ℕ) : ‖f (k+1)-f k‖ ≤ 2*Real.pi*|θ| := by
    dsimp [f]
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,OAI.Problem337.RealPhase.phase_add,
      ←mul_sub_one,norm_mul,OAI.Problem337.RealPhase.norm_phase,one_mul]
    simpa only [OAI.Problem337.RealPhase.phase,Real.norm_eq_abs,abs_mul,abs_two,
      abs_of_pos Real.pi_pos] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*θ))
  have h := sum_range_by_parts (R:=ℂ) f g (X+1)
  simp only [smul_eq_mul,Nat.add_sub_cancel] at h
  change ‖∑ k ∈ range (X+1), f k*g k‖ ≤ _
  rw [h]
  apply (norm_sub_le ..).trans
  rw [norm_mul,show ‖f X‖=1 from OAI.Problem337.RealPhase.norm_phase _,one_mul]
  apply (add_le_add (hg X le_rfl) ((norm_sum_le ..).trans ?_)).trans_eq (show C+(X:ℝ)*(2*Real.pi*|θ| *C)=_ by ring)
  calc
    _ ≤ ∑ _k ∈ range X, (2*Real.pi*|θ|)*C := by
      apply sum_le_sum
      intro k hk
      rw [norm_mul]
      exact mul_le_mul (hdiff k) (hg k (mem_range.mp hk).le) (norm_nonneg _) (by positivity)
    _ = _ := by simp

/-- A continuous frequency displacement and the shifted progression weight are
both present. Each modulus may have its own signed coefficient. -/
theorem triple_major_projection (Q R j X lo hi y L U V W r : ℕ) (hR : 0 < R) (hj : U+1 ≤ 2^j)
    (Y : ℝ) (hY : 0 < Y) (hMN : ((W+1:ℕ):ℝ)*((U+1:ℕ):ℝ) ≤ 4*X)
    (hM : ((W+1:ℕ):ℝ)*Y^2 ≤ 4*X) (hN : ((U+1:ℕ):ℝ)*Y^2 ≤ 4*X)
    (hr : Y ≤ R) (hQ : (R:ℝ)*Y ≤ Real.sqrt X) {s : ℕ} (ψ : DirichletCharacter ℂ s)
    (w : ℕ → ℂ) (hw : ∀ d ∈ Icc 1 Q, ‖w d‖ ≤ 1) (θ : ℝ) :
    ‖∑ k ∈ tripleValues X lo hi y L U V W, OAI.Problem337.RealPhase.phase (θ*k)*
      (ψ (k:ZMod s)*largeConductorWeight Q R r k w)‖ ≤
      (1+2*Real.pi*|θ| *X)*(2*(harmonic Q:ℝ)^2*((j:ℝ)+1)*
      ((4+16*Real.sqrt (harmonic ((2*R)^2):ℝ)+8*(harmonic ((2*R)^2):ℝ))*(X:ℝ)/Y)) := by
  let A := tripleValues X lo hi y L U V W
  let F := fun k : ℕ => ψ (k:ZMod s)*largeConductorWeight Q R r k w
  let g := fun k : ℕ => if k ∈ A then F k else 0
  have he (T : ℕ) (hTX : T ≤ X) : (range (T+1)).filter (fun k => k ∈ A) = tripleValues T lo hi y L U V W := by
    rw [←triple_prefix T X lo hi y L U V W hTX]
    ext k
    simp only [mem_filter,mem_range,A,Nat.lt_succ_iff]
    exact and_comm
  have hscale := conductor_sieve_size (Nat.cast_nonneg X) hY R (W+1) (U+1) hR hMN hM hN hr hQ
  have hprefix (T : ℕ) (hTX : T ≤ X) :
      ‖∑ k ∈ range (T+1), g k‖ ≤ 2*(harmonic Q:ℝ)^2*((j:ℝ)+1)*
      ((4+16*Real.sqrt (harmonic ((2*R)^2):ℝ)+8*(harmonic ((2*R)^2):ℝ))*(X:ℝ)/Y) := by
    change ‖∑ k ∈ range (T+1), if k ∈ A then F k else 0‖ ≤ _
    rw [←sum_filter,he T hTX]
    apply (project_sum_le ψ _ Q R r w hw).trans
    apply (triple_major_high_conductors Q R j T lo hi y L U V W hR hj ψ).trans
    convert mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ 2*(harmonic Q:ℝ)^2*((j:ℝ)+1)) using 1
    ring
  have h := phase_partial_sums θ g hprefix
  simpa only [g,mul_ite,mul_zero,←sum_filter,he X le_rfl,F] using h

private theorem periodic_weight_sum {s : ℕ} [NeZero s] (A : Finset ℕ) (f : ℕ → ℂ)
    (hA : ∀ k ∈ A, k.Coprime s) (u : ZMod s → ℂ) (hu : ∀ r, ‖u r‖ ≤ 1) {C : ℝ}
    (hC : 0 ≤ C) (ht : ∀ ψ : DirichletCharacter ℂ s, ‖∑ k ∈ A, ψ (k:ZMod s)*f k‖ ≤ C) :
    ‖∑ k ∈ A, u (k:ZMod s)*f k‖ ≤ (s:ℝ)*C := by
  let T := fun r : ZMod s => A.filter (fun k : ℕ => (k:ZMod s)=r)
  have hf (r : ZMod s) : ‖∑ k ∈ T r, f k‖ ≤ C := by
    by_cases hr : IsUnit r
    · have he : (∑ k ∈ T r, f k) = (s.totient:ℂ)⁻¹*
          ∑ χ : DirichletCharacter ℂ s, χ r⁻¹ * (∑ k ∈ A, χ (k:ZMod s)*f k) := by
        change (∑ k ∈ A.filter _, f k) = _
        rw [sum_filter]
        simp only [mul_sum]
        conv_rhs => rw [sum_comm]
        apply sum_congr rfl
        intro k _
        calc
          _ = ((s.totient:ℂ)⁻¹*(∑ χ : DirichletCharacter ℂ s, χ r⁻¹*χ (k:ZMod s)))*f k := by
            rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hr]
            have hφ : (s.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos s)).ne'
            by_cases hk : (k:ZMod s)=r
            · simp [hk,hφ]
            · simp [hk,Ne.symm hk]
          _ = _ := by simp only [sum_mul,mul_sum]; apply sum_congr rfl; intro χ _; ring
      rw [he,norm_mul,norm_inv,Complex.norm_natCast]
      have hn : (Fintype.card (DirichletCharacter ℂ s):ℝ) = s.totient := by
        have hc := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ s
        rw [Nat.card_eq_fintype_card] at hc
        exact_mod_cast hc
      have hsum : ‖∑ χ : DirichletCharacter ℂ s, χ r⁻¹ * (∑ k ∈ A, χ (k:ZMod s)*f k)‖ ≤ (s.totient:ℝ)*C := by
        apply (norm_sum_le ..).trans
        calc
          _ ≤ ∑ _χ : DirichletCharacter ℂ s, C := by
            apply sum_le_sum
            intro χ _
            rw [norm_mul]
            simpa only [one_mul] using mul_le_mul (χ.norm_le_one _) (ht χ) (norm_nonneg _) zero_le_one
          _ = _ := by simp [hn]
      have hφ : (s.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos s)).ne'
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp)
    · have he : T r = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro k hk
        obtain ⟨hk,he⟩ := mem_filter.mp hk
        exact hr (he ▸ (ZMod.isUnit_iff_coprime k s).mpr (hA k hk)))
      simpa only [he,sum_empty,norm_zero] using hC
  have ht' : (∑ k ∈ A, u (k:ZMod s)*f k) = ∑ r : ZMod s, u r*∑ k ∈ T r, f k := by
    rw [←sum_fiberwise_of_maps_to (fun k (_ : k ∈ A) => mem_univ (k:ZMod s)) (fun k => u (k:ZMod s)*f k)]
    apply sum_congr rfl
    intro r _
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [(mem_filter.mp hk).2]
  rw [ht']
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _r : ZMod s, C := by
      apply sum_le_sum
      intro r _
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul (hu r) (hf r) (norm_nonneg _) zero_le_one
    _ = _ := by simp [ZMod.card]

private theorem product_coprime {X lo hi y L U V W s : ℕ} (hs : 0<s) (hslo : s ≤ lo)
    (k : ℕ) (hk : k ∈ tripleValues X lo hi y L U V W) : k.Coprime s := by
  obtain ⟨⟨c,m⟩,h,rfl⟩ := mem_image.mp hk
  obtain ⟨hp,hc,hbc,_⟩ := mem_filter.mp h
  obtain ⟨ha,hb,hlo,_,hab,_⟩ := (mem_filter.mp (mem_product.mp hp).2).2
  have hh {p : ℕ} (hp : p.Prime) (h : lo < p) : p.Coprime s :=
    hp.coprime_iff_not_dvd.mpr (fun hd => (not_lt_of_ge (Nat.le_of_dvd hs hd)) (hslo.trans_lt h))
  have hm := (hh ha hlo).mul_left (hh hb (hlo.trans_le hab))
  change (m.minFac*largerFactor m).Coprime s at hm
  rw [show m.minFac*largerFactor m=m from Nat.mul_div_cancel' (Nat.minFac_dvd _)] at hm
  exact (hh hc (hlo.trans_le (hab.trans hbc))).mul_left hm

private theorem phase_period (a : ℤ) {s : ℕ} (hs : 0<s) (k : ℕ) :
    OAI.Problem337.RealPhase.phase (((a:ℝ)/s)*k) =
      OAI.Problem337.RealPhase.phase (((a:ℝ)/s)*(Nat.mod k s)) := by
  have he : ((a:ℝ)/s)*k = ((a:ℝ)/s)*Nat.mod k s + ((a*((k/s:ℕ):ℤ):ℤ):ℝ) := by
    have hk : (k:ℝ) = (Nat.mod k s:ℕ)+(s:ℝ)*(k/s:ℕ) := by exact_mod_cast (Nat.mod_add_div k s).symm
    have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    simp only [Int.cast_mul,Int.cast_natCast]
    conv_lhs => rw [hk]
    field_simp
  have hint (z : ℤ) : OAI.Problem337.RealPhase.phase z = 1 := by
    rw [OAI.Problem337.RealPhase.phase,←OAI.Problem337.VaughanBilinear.phase_eq_geometric_phase,
      OAI.Problem337.VaughanBilinear.phase_int]
  rw [he,OAI.Problem337.RealPhase.phase_add,hint,mul_one]

/-- The high-conductor projection of the shifted sieve on a major arc centered
at any rational of denominator at most the smallest permitted prime factor. -/
theorem triple_rational_major_arc (Q R j X lo hi y L U V W r s : ℕ)
    (hs : 0 < s) (hslo : s ≤ lo) (a : ℤ) (θ : ℝ)
    (hR : 0 < R) (hj : U+1 ≤ 2^j) (Y : ℝ) (hY : 0 < Y)
    (hMN : ((W+1:ℕ):ℝ)*((U+1:ℕ):ℝ) ≤ 4*X)
    (hM : ((W+1:ℕ):ℝ)*Y^2 ≤ 4*X) (hN : ((U+1:ℕ):ℝ)*Y^2 ≤ 4*X)
    (hr : Y ≤ R) (hQ : (R:ℝ)*Y ≤ Real.sqrt X)
    (w : ℕ → ℂ) (hw : ∀ d ∈ Icc 1 Q, ‖w d‖ ≤ 1) :
    ‖∑ k ∈ tripleValues X lo hi y L U V W, OAI.Problem337.RealPhase.phase ((((a:ℝ)/s)+θ)*k)*
      largeConductorWeight Q R r k w‖ ≤
      (s:ℝ)*((1+2*Real.pi*|θ| *X)*(2*(harmonic Q:ℝ)^2*((j:ℝ)+1)*
      ((4+16*Real.sqrt (harmonic ((2*R)^2):ℝ)+8*(harmonic ((2*R)^2):ℝ))*(X:ℝ)/Y))) := by
  let : NeZero s := ⟨hs.ne'⟩
  let A := tripleValues X lo hi y L U V W
  let f := fun k : ℕ => OAI.Problem337.RealPhase.phase (θ*k)*largeConductorWeight Q R r k w
  let u := fun z : ZMod s => OAI.Problem337.RealPhase.phase (((a:ℝ)/s)*z.val)
  have he (k : ℕ) : OAI.Problem337.RealPhase.phase ((((a:ℝ)/s)+θ)*k)*largeConductorWeight Q R r k w =
      u (k:ZMod s)*f k := by
    dsimp only [u,f]
    rw [add_mul,OAI.Problem337.RealPhase.phase_add,phase_period a hs k,ZMod.val_natCast,mul_assoc]
    rfl
  simp_rw [he]
  apply periodic_weight_sum A f (product_coprime hs hslo) u (fun _ => (OAI.Problem337.RealPhase.norm_phase _).le) (by
    have hH := OAI.Problem337.DivisorSquareMean.real_harmonic_nonneg ((2*R)^2)
    positivity)
  intro ψ
  have hh := triple_major_projection Q R j X lo hi y L U V W r hR hj Y hY hMN hM hN hr hQ ψ w hw θ
  convert hh using 2
  apply sum_congr rfl
  intro k _
  dsimp [f]
  ring

def roughModulus (P d : ℕ) : Prop := ∀ p ∈ d.primeFactors, P < p

theorem nonprincipal_conductor_large {P d : ℕ} (hd : 0<d) (hrough : roughModulus P d)
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) : P < χ.conductor := by
  let : NeZero d := ⟨hd.ne'⟩
  have hne : χ.conductor ≠ 1 := fun he => hχ (χ.eq_one_iff_conductor_eq_one.mpr he)
  let p := χ.conductor.minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hpd := (Nat.minFac_dvd χ.conductor).trans χ.conductor_dvd_level
  exact (hrough p (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne'⟩)).trans_le
    (Nat.le_of_dvd (Nat.pos_of_ne_zero χ.conductor_ne_zero) (Nat.minFac_dvd _))

private theorem prime_multiple_mass (P D p : ℕ) (hP : 0<P) (hp : p.Prime) (hpp : P<p)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 D) :
    (∑ d ∈ S.filter (fun d => p ∣ d), (1:ℝ)/d.totient) ≤ (harmonic D:ℝ)^2/P := by
  let A := S.filter (fun d => p ∣ d)
  have hinj : Set.InjOn (fun d : ℕ => d/p) A := by
    intro x hx y hy he
    change x/p=y/p at he
    calc x = x/p*p := (Nat.div_mul_cancel (mem_filter.mp hx).2).symm
         _ = y/p*p := by rw [he]
         _ = y := Nat.div_mul_cancel (mem_filter.mp hy).2
  have hsub : A.image (fun d => d/p) ⊆ Icc 1 D := by
    apply image_subset_iff.mpr
    intro d hd
    obtain ⟨hs',hdvd⟩ := mem_filter.mp hd
    obtain ⟨hd0,hD⟩ := mem_Icc.mp (hs hs')
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd0 hdvd) hp.pos,(Nat.div_le_self ..).trans hD⟩
  have hφ : P ≤ p.totient := by rw [Nat.totient_prime hp]; omega
  calc
    _ ≤ ∑ d ∈ A, (1/(P:ℝ))*(1/(d/p).totient) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hm,hdvd⟩ := mem_filter.mp hd
      have hd0 := (mem_Icc.mp (hs hm)).1
      have hk0 := Nat.div_pos (Nat.le_of_dvd hd0 hdvd) hp.pos
      have hphi := (Nat.mul_le_mul_right (d/p).totient hφ).trans (Nat.totient_super_multiplicative p (d/p))
      rw [Nat.mul_div_cancel' hdvd] at hphi
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (mul_pos (by exact_mod_cast hP)
        (by exact_mod_cast Nat.totient_pos.mpr hk0)) (by exact_mod_cast hphi)
    _ = (1/(P:ℝ))*∑ k ∈ A.image (fun d => d/p), (1:ℝ)/k.totient := by rw [sum_image hinj,mul_sum]
    _ ≤ (1/(P:ℝ))*(harmonic D:ℝ)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (sum_totient_reciprocal_le D)
    _ = _ := by ring

/-- Removing the coprimality indicator from the principal term costs one
reciprocal cutoff for each distinct prime factor of the argument. -/
theorem rough_principal_error {P D n : ℕ} (hP : 0<P) (hn : 0<n) (S : Finset ℕ)
    (hs : S ⊆ Icc 1 D) (hr : ∀ d ∈ S, roughModulus P d) (w : ℕ → ℂ) (hw : ∀ d ∈ S, ‖w d‖ ≤ 1) :
    ‖(∑ d ∈ S, w d/(d.totient:ℂ)) -
      (∑ d ∈ S, if n.Coprime d then w d/(d.totient:ℂ) else 0)‖ ≤
      (n.primeFactors.card:ℝ)*(harmonic D:ℝ)^2/P := by
  let B := n.primeFactors.filter (fun p => P<p)
  have hterm (d : ℕ) (hd : d ∈ S) :
      ‖w d/(d.totient:ℂ) - (if n.Coprime d then w d/(d.totient:ℂ) else 0)‖ ≤
        ∑ p ∈ B, if p ∣ d then (1:ℝ)/d.totient else 0 := by
    by_cases hh : n.Coprime d
    · simp only [ite_eq_left hh,sub_self,norm_zero]
      exact sum_nonneg (fun p _ => by split_ifs <;> positivity)
    · obtain ⟨p,hp,hpn,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
      have hm : p ∈ B := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.ne'⟩,
        hr d hd p (Nat.mem_primeFactors.mpr ⟨hp,hpd,(Nat.one_le_iff_ne_zero.mp (mem_Icc.mp (hs hd)).1)⟩)⟩
      simp only [ite_eq_right hh,sub_zero,norm_div,Complex.norm_natCast]
      apply (div_le_div_of_nonneg_right (hw d hd) (Nat.cast_nonneg _)).trans
      simpa only [ite_eq_left hpd] using single_le_sum (s:=B)
        (f:=fun p => if p ∣ d then (1:ℝ)/d.totient else 0) (fun p _ => by split_ifs <;> positivity) hm
  rw [←sum_sub_distrib]
  apply (norm_sum_le ..).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_comm]
  calc
    _ ≤ ∑ _p ∈ B, (harmonic D:ℝ)^2/P := by
      apply sum_le_sum
      intro p hp
      rw [←sum_filter]
      exact prime_multiple_mass P D p hP (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1 (mem_filter.mp hp).2 S hs
    _ = (B.card:ℝ)*((harmonic D:ℝ)^2/P) := by simp
    _ ≤ (n.primeFactors.card:ℝ)*((harmonic D:ℝ)^2/P) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le ..) (by positivity)
    _ = _ := by ring

theorem triple_principal_error {P D lo hi y n : ℕ} (hP : 0<P) (hn : ChenSieve.triple lo hi y n)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 D) (hr : ∀ d ∈ S, roughModulus P d)
    (w : ℕ → ℂ) (hw : ∀ d ∈ S, ‖w d‖ ≤ 1) :
    ‖(∑ d ∈ S, w d/(d.totient:ℂ)) -
      (∑ d ∈ S, if n.Coprime d then w d/(d.totient:ℂ) else 0)‖ ≤ 3*(harmonic D:ℝ)^2/P := by
  obtain ⟨a,b,c,ha,hb,hc,_,_,_,_,_,rfl⟩ := hn
  have hsub : (a*b*c).primeFactors ⊆ {a,b,c} := by
    intro p hp
    obtain ⟨hprime,hdvd,_⟩ := Nat.mem_primeFactors.mp hp
    rcases hprime.dvd_mul.mp hdvd with hp | hp
    · rcases hprime.dvd_mul.mp hp with hp | hp
      · simp [(Nat.prime_dvd_prime_iff_eq hprime ha).mp hp]
      · simp [(Nat.prime_dvd_prime_iff_eq hprime hb).mp hp]
    · simp [(Nat.prime_dvd_prime_iff_eq hprime hc).mp hp]
  have hcard : (a*b*c).primeFactors.card ≤ 3 := calc
    _ ≤ ({a,b,c} : Finset ℕ).card := card_le_card hsub
    _ ≤ _ := by
      have h₁ := card_insert_le a ({b,c}:Finset ℕ)
      have h₂ := card_insert_le b ({c}:Finset ℕ)
      simp only [card_singleton] at h₂
      omega
  apply (rough_principal_error hP (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) S hs hr w hw).trans
  gcongr
  exact_mod_cast hcard

private theorem rough_residue_split {P d : ℕ} (hP : 0<P) (hd : 0<d) (hr : roughModulus P d)
    (r k : ℕ) (hunit : r.Coprime d) :
    (if Nat.ModEq d r k then (1:ℂ) else 0) =
      (if k.Coprime d then (d.totient:ℂ)⁻¹ else 0) +
        residueProjection ((univ : Finset (DirichletCharacter ℂ d)).filter
          (fun χ => P < χ.conductor)) r k := by
  let : NeZero d := ⟨hd.ne'⟩
  have hset : (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => P < χ.conductor) =
      univ.erase (1 : DirichletCharacter ℂ d) := by
    ext χ
    simp only [mem_filter,mem_univ,true_and,mem_erase,and_true]
    by_cases hχ : χ=1
    · subst χ
      simp only [DirichletCharacter.conductor_one,ne_self_iff_false,iff_false]
      omega
    · exact ⟨fun _ => hχ,fun _ => nonprincipal_conductor_large hd hr hχ⟩
  have hu : IsUnit (r:ZMod d) := (ZMod.isUnit_iff_coprime ..).mpr hunit
  have hu' : IsUnit ((r:ZMod d)⁻¹) := by
    obtain ⟨v,hv⟩ := hu
    rw [←hv,ZMod.inv_coe_unit]
    exact Units.isUnit _
  rw [←full_residue_projection hd r k hunit,hset,residueProjection,residueProjection,
    ←sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ d)),mul_add,MulChar.one_apply hu',one_mul]
  by_cases hk : k.Coprime d
  · rw [ite_eq_left hk,MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).mpr hk),mul_one,add_comm]
  · rw [ite_eq_right hk,(1 : DirichletCharacter ℂ d).map_nonunit (fun h => hk ((ZMod.isUnit_iff_coprime ..).mp h)),
      mul_zero,add_zero,zero_add]

/-- Pointwise comparison with the constant principal density for the complete
rough-divisor progression weight at a genuine three-prime product. -/
theorem triple_rough_progressions {P D lo hi y n : ℕ} (hP : 0<P) (hn : ChenSieve.triple lo hi y n)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 D) (hr : ∀ d ∈ S, roughModulus P d)
    (r : ℕ) (hu : ∀ d ∈ S, r.Coprime d) (w : ℕ → ℂ) (hw : ∀ d ∈ S, ‖w d‖ ≤ 1) :
    ‖(∑ d ∈ S, if Nat.ModEq d r n then w d else 0) -
        (∑ d ∈ S, w d/(d.totient:ℂ)) -
        (∑ d ∈ S, w d * residueProjection ((univ : Finset (DirichletCharacter ℂ d)).filter
          (fun χ => P < χ.conductor)) r n)‖ ≤ 3*(harmonic D:ℝ)^2/P := by
  have he : (∑ d ∈ S, if Nat.ModEq d r n then w d else 0) =
      (∑ d ∈ S, if n.Coprime d then w d/(d.totient:ℂ) else 0) +
      ∑ d ∈ S, w d * residueProjection ((univ : Finset (DirichletCharacter ℂ d)).filter
          (fun χ => P < χ.conductor)) r n := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    have hh := congrArg (fun z : ℂ => w d*z) (rough_residue_split hP (mem_Icc.mp (hs hd)).1 (hr d hd) r n (hu d hd))
    simpa only [mul_ite,mul_one,mul_zero,mul_add,div_eq_mul_inv] using hh
  rw [he,add_sub_right_comm,add_sub_cancel_right,norm_sub_rev]
  exact triple_principal_error hP hn S hs hr w hw

private theorem dyadic_projection (P d J r k : ℕ) :
    residueProjection ((univ : Finset (DirichletCharacter ℂ d)).filter
      (fun χ => χ.conductor ∈ Ioc P (P*2^J))) r k =
    ∑ i ∈ range J, residueProjection ((univ : Finset (DirichletCharacter ℂ d)).filter
      (fun χ => χ.conductor ∈ Ioc (P*2^i) (2*(P*2^i)))) r k := by
  induction J with
  | zero => simp [residueProjection]
  | succ i ih =>
    rw [sum_range_succ,←ih]
    let R := P*2^i
    let t := fun u v : ℕ => (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.conductor ∈ Ioc u v)
    have hle : P ≤ R := Nat.le_mul_of_pos_right _ (by positivity)
    have hpow : P*2^(i+1)=2*R := by dsimp [R]; rw [pow_succ]; ring
    have he : t P (2*R) = t P R ∪ t R (2*R) := by
      ext χ
      simp only [t,mem_union,mem_filter,mem_univ,true_and,mem_Ioc]
      omega
    have hd : Disjoint (t P R) (t R (2*R)) := by
      apply disjoint_left.mpr
      intro χ hχ hχ'
      exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hχ).2).2) (mem_Ioc.mp (mem_filter.mp hχ').2).1
    change residueProjection (t P (P*2^(i+1))) r k = residueProjection (t P R) r k + residueProjection (t R (2*R)) r k
    rw [hpow,he,residueProjection,sum_union hd,mul_add]
    rfl

private theorem all_conductor_bands {Q P J r k : ℕ} (hQ : Q ≤ P*2^J) (S : Finset ℕ)
    (hs : S ⊆ Icc 1 Q) (w : ℕ → ℂ) :
    (∑ d ∈ S, w d * residueProjection ((univ : Finset (DirichletCharacter ℂ d)).filter
      (fun χ => P < χ.conductor)) r k) =
      ∑ i ∈ range J, largeConductorWeight Q (P*2^i) r k (fun d => if d ∈ S then w d else 0) := by
  have he : (Icc 1 Q).filter (fun d => d ∈ S) = S := by ext d; exact mem_filter.trans ⟨And.right,fun hd => ⟨hs hd,hd⟩⟩
  simp only [largeConductorWeight,ite_mul,zero_mul,←sum_filter,he]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hd0,hdQ⟩ := mem_Icc.mp (hs hd)
  have hset : (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => P < χ.conductor) =
      univ.filter (fun χ => χ.conductor ∈ Ioc P (P*2^J)) := by
    ext χ
    have hle := (Nat.le_of_dvd hd0 χ.conductor_dvd_level).trans (hdQ.trans hQ)
    simp only [mem_filter,mem_univ,true_and,mem_Ioc,hle,and_true]
  rw [hset,dyadic_projection,mul_sum]

private theorem block_triples (X lo hi y L U V W : ℕ) :
    tripleValues X lo hi y L U V W ⊆ (Icc 1 X).filter (ChenSieve.triple lo hi y) := by
  intro k hk
  obtain ⟨⟨c,m⟩,h,rfl⟩ := mem_image.mp hk
  obtain ⟨hrow,hc,hbc,hsize⟩ := mem_filter.mp h
  obtain ⟨ha,hb,hlo,hhi,hab,hy⟩ := (mem_filter.mp (mem_product.mp hrow).2).2
  have hm : m.minFac*largerFactor m=m := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hp : 0 < m := (Nat.mul_pos ha.pos hb.pos).trans_eq hm
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hc.pos hp,hsize⟩,m.minFac,largerFactor m,c,
    ha,hb,hc,hlo,hhi,hab,hy,hbc,by dsimp only; rw [hm,mul_comm]⟩

/-- For rough sieve divisors the entire long progression weight may be replaced
on a rational major arc by its constant density on a block of actual triples. -/
theorem triple_major_rough_comparison (Q P J j X lo hi y L U V W r s : ℕ) (hP : 0<P)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 Q) (hrough : ∀ d ∈ S, roughModulus P d)
    (hu : ∀ d ∈ S, r.Coprime d) (w : ℕ → ℂ) (hw : ∀ d ∈ S, ‖w d‖ ≤ 1)
    (hs0 : 0<s) (hslo : s ≤ lo) (a : ℤ) (θ Y : ℝ) (hY : 0<Y) (hr : Y ≤ P)
    (hQ : Q ≤ P*2^J) (hQX : ((P*2^J:ℕ):ℝ)*Y ≤ Real.sqrt X) (hj : U+1 ≤ 2^j)
    (hMN : ((W+1:ℕ):ℝ)*((U+1:ℕ):ℝ) ≤ 4*X)
    (hM : ((W+1:ℕ):ℝ)*Y^2 ≤ 4*X) (hN : ((U+1:ℕ):ℝ)*Y^2 ≤ 4*X) :
    let H := (harmonic ((2*(P*2^J))^2):ℝ)
    let e := fun k : ℕ => OAI.Problem337.RealPhase.phase ((((a:ℝ)/s)+θ)*k)
    ‖∑ k ∈ tripleValues X lo hi y L U V W, e k *
      ((∑ d ∈ S, if Nat.ModEq d r k then w d else 0) - (∑ d ∈ S, w d/(d.totient:ℂ)))‖ ≤
      (X:ℝ)*(3*(harmonic Q:ℝ)^2/P) +
      (J:ℝ)*((s:ℝ)*((1+2*Real.pi*|θ| *X)*(2*(harmonic Q:ℝ)^2*((j:ℝ)+1)*
        ((4+16*Real.sqrt H+8*H)*(X:ℝ)/Y)))) := by
  dsimp only
  let A := tripleValues X lo hi y L U V W
  let e := fun k : ℕ => OAI.Problem337.RealPhase.phase ((((a:ℝ)/s)+θ)*k)
  let w' := fun d : ℕ => if d ∈ S then w d else 0
  let F := fun k : ℕ => (∑ d ∈ S, if Nat.ModEq d r k then w d else 0) - ∑ d ∈ S, w d/(d.totient:ℂ)
  let G := fun i k : ℕ => largeConductorWeight Q (P*2^i) r k w'
  let D := 3*(harmonic Q:ℝ)^2/P
  let H := (harmonic ((2*(P*2^J))^2):ℝ)
  let C := (s:ℝ)*((1+2*Real.pi*|θ| *X)*(2*(harmonic Q:ℝ)^2*((j:ℝ)+1)*
        ((4+16*Real.sqrt H+8*H)*(X:ℝ)/Y)))
  have hE (k : ℕ) (hk : k ∈ A) : ‖F k-∑ i ∈ range J, G i k‖ ≤ D := by
    have ht := (mem_filter.mp (block_triples X lo hi y L U V W hk)).2
    have h := triple_rough_progressions hP ht S hs hrough r hu w hw
    rw [all_conductor_bands (r:=r) (k:=k) hQ S hs w] at h
    exact h
  have hcard : A.card ≤ X := by
    have h := (block_triples X lo hi y L U V W).trans (filter_subset ..)
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card h
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsmall : ‖∑ k ∈ A, e k*(F k-∑ i ∈ range J, G i k)‖ ≤ X*D := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _k ∈ A, D := sum_le_sum (fun k hk => by rw [norm_mul,show ‖e k‖=1 from OAI.Problem337.RealPhase.norm_phase _,one_mul]; exact hE k hk)
      _ = (A.card:ℝ)*D := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hD
  have hw' (d : ℕ) (_ : d ∈ Icc 1 Q) : ‖w' d‖ ≤ 1 := by
    by_cases h : d ∈ S <;> simp [w',h,hw]
  have hbig (i : ℕ) (hi' : i ∈ range J) : ‖∑ k ∈ A, e k*G i k‖ ≤ C := by
    have hiJ := (mem_range.mp hi').le
    have hle : P*2^i ≤ P*2^J := by gcongr
    have hlo' := Nat.le_mul_of_pos_right P (by positivity : 0<2^i)
    have hR : 0<P*2^i := by positivity
    have hh := triple_rational_major_arc Q (P*2^i) j X lo hi y L U V W r s hs0 hslo a θ hR hj Y hY
      hMN hM hN (hr.trans (by exact_mod_cast hlo'))
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hY.le).trans hQX) w' hw'
    have hH : (harmonic ((2*(P*2^i))^2):ℝ) ≤ H :=
      OAI.Problem337.DivisorSquareMean.real_harmonic_mono (by gcongr)
    apply hh.trans
    dsimp only [C]
    gcongr
  change ‖∑ k ∈ A, e k*F k‖ ≤ (X:ℝ)*D+(J:ℝ)*C
  have he : (∑ k ∈ A, e k*F k) =
      (∑ k ∈ A, e k*(F k-∑ i ∈ range J,G i k)) + ∑ i ∈ range J,∑ k ∈ A,e k*G i k := by
    conv_rhs => rhs; rw [sum_comm]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [←mul_sum,←mul_add,sub_add_cancel]
  rw [he]
  apply (norm_add_le ..).trans (add_le_add hsmall ((norm_sum_le ..).trans ?_))
  calc
    _ ≤ ∑ _i ∈ range J, C := sum_le_sum hbig
    _ = _ := by simp

private theorem shell_large_sieve_bounds {X lo j i : ℕ} {Y : ℝ}
    (hi' : i ∈ range (Nat.log 2 X+1)) (hj : X+1≤2^j) (hcut : Y^2≤(lo+1:ℕ)) (hloX : lo+1≤X) :
    let U := min (2^(i+1)-1) (X/(lo+1))
    let W := min (X/2^i) (X/(lo+1))
    U+1≤2^j ∧ ((W+1:ℕ):ℝ)*((U+1:ℕ):ℝ)≤4*X ∧
      ((W+1:ℕ):ℝ)*Y^2≤4*X ∧ ((U+1:ℕ):ℝ)*Y^2≤4*X := by
  let U := min (2^(i+1)-1) (X/(lo+1))
  let W := min (X/2^i) (X/(lo+1))
  have hX : 0 < X := by omega
  have hiLog : i ≤ Nat.log 2 X := Nat.le_of_lt_succ (mem_range.mp hi')
  have hp : 2^i ≤ X := (Nat.pow_le_pow_right (by decide : 0<2) hiLog).trans (Nat.pow_log_le_self _ hX.ne')
  have hu' : U ≤ X/(lo+1) := min_le_right ..
  have hw' : W ≤ X/(lo+1) := min_le_right ..
  have hUx : U ≤ X := hu'.trans (Nat.div_le_self ..)
  have hD (K : ℕ) (hK : K ≤ X/(lo+1)) : ((K+1:ℕ):ℝ)*Y^2 ≤ 4*X := by
    have hh : K*(lo+1) ≤ X := (Nat.le_div_iff_mul_le (Nat.succ_pos lo)).mp hK
    have hn : (K+1)*(lo+1) ≤ 4*X := by rw [Nat.add_mul,one_mul]; omega
    exact (mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg (α:=ℝ) (K+1))).trans (by exact_mod_cast hn)
  have hprod : (W+1)*(U+1) ≤ 4*X := by
    have h₁ : U ≤ 2^(i+1)-1 := min_le_left ..
    have h₂ : W ≤ X/2^i := min_le_left ..
    have hpow : 0 < 2^(i+1) := by positivity
    have hx : U+1 ≤ 2^(i+1) := by omega
    have h₃ : U+1 ≤ 2*2^i := hx.trans_eq (by rw [pow_succ,Nat.mul_comm])
    have h₄ := (Nat.le_div_iff_mul_le (by positivity : 0<2^i)).mp h₂
    calc
      _ ≤ (W+1)*(2*2^i) := Nat.mul_le_mul_left _ h₃
      _ = 2*(W*2^i)+2*(2^i) := by ring
      _ ≤ _ := by omega
  exact ⟨(Nat.succ_le_succ hUx).trans hj,by exact_mod_cast hprod,hD W hw',hD U hu'⟩

/-- Major-arc comparison for the complete switched triple and all rough sieve
divisors through Q, including the principal density and all conductor blocks. -/
theorem full_triple_major_rough (Q P J j X lo hi y r s : ℕ) (hP : 0 < P)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 Q) (hrough : ∀ d ∈ S, roughModulus P d)
    (hu : ∀ d ∈ S, r.Coprime d) (w : ℕ → ℂ) (hw : ∀ d ∈ S, ‖w d‖ ≤ 1)
    (hs0 : 0 < s) (hslo : s ≤ lo) (a : ℤ) (θ Y : ℝ) (hY : 0 < Y) (hr : Y ≤ P)
    (hQ : Q ≤ P*2^J) (hQX : ((P*2^J:ℕ):ℝ)*Y ≤ Real.sqrt X) (hj : X+1 ≤ 2^j)
    (hcut : Y^2 ≤ (lo+1:ℕ)) (hloX : lo+1 ≤ X) :
    let H := (harmonic ((2*(P*2^J))^2):ℝ)
    let e := fun k : ℕ => OAI.Problem337.RealPhase.phase ((((a:ℝ)/s)+θ)*k)
    ‖∑ k ∈ (Icc 1 X).filter (ChenSieve.triple lo hi y), e k *
      ((∑ d ∈ S, if Nat.ModEq d r k then w d else 0) - (∑ d ∈ S, w d/(d.totient:ℂ)))‖ ≤
      ((Nat.log 2 X+1:ℕ):ℝ) * ((X:ℝ)*(3*(harmonic Q:ℝ)^2/P) +
      (J:ℝ)*((s:ℝ)*((1+2*Real.pi*|θ| *X)*(2*(harmonic Q:ℝ)^2*((j:ℝ)+1)*
        ((4+16*Real.sqrt H+8*H)*(X:ℝ)/Y))))) := by
  dsimp only
  rw [triple_shell_sum]
  apply (norm_sum_le ..).trans
  rw [←show ∀ x : ℝ, (∑ _i ∈ range (Nat.log 2 X+1), x) = ((Nat.log 2 X+1:ℕ):ℝ)*x from by intro x; simp]
  apply sum_le_sum
  intro i hi'
  obtain ⟨hU,hArea,hW,hHeight⟩ := shell_large_sieve_bounds hi' hj hcut hloX
  exact triple_major_rough_comparison Q P J j X lo hi y (2^i) _ 1 _ r s hP S hs hrough hu w hw
    hs0 hslo a θ Y hY hr hQ hQX hU hArea hW hHeight

end ConductorArcs

namespace LongDivisors
open Finset OAI.Problem337 OAI.LargePrimeGaps
open OAI.Problem337.RationalPhaseSpacing

def progressionSum (X i d : ℕ) (θ : ℝ) : ℂ :=
  ∑ j ∈ (range (X/i+1)).filter (fun j => d ∣ i*j+2), RealPhase.phase (θ*(i*j:ℕ))

private theorem progression_bound (X i d : ℕ) (hi : 0 < i) (hd : 0 < d)
    (hod : ¬2 ∣ d) (hlevel : i*d ≤ X) (θ : ℝ) :
    ‖progressionSum X i d θ‖ ≤ truncatedInv (((2*X:ℕ):ℝ)/(i*d:ℕ)) (intDistance (θ*(i*d:ℕ))) := by
  let s := (range (X/i+1)).filter (fun j => d ∣ i*j+2)
  have h0 := truncatedInv_nonneg (by positivity : 0 ≤ ((2*X:ℕ):ℝ)/(i*d:ℕ)) (intDistance_nonneg (θ*(i*d:ℕ)))
  by_cases hs : s.Nonempty
  · obtain ⟨v,hv⟩ := hs
    obtain ⟨hvX,hvD⟩ := mem_filter.mp hv
    have hgv : i.gcd d ∣ i*v := (Nat.gcd_dvd_left i d).trans (dvd_mul_right _ _)
    have hg2 : i.gcd d ∣ 2 := (Nat.dvd_add_right hgv).mp ((Nat.gcd_dvd_right i d).trans hvD)
    have hic : i.Coprime d := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hg2 with h | h
      · exact h
      · exact False.elim (hod (h ▸ Nat.gcd_dvd_right i d))
    let r := Nat.mod v d
    have hr : r<d := Nat.mod_lt _ hd
    have hrv : r ≤ X/i := (Nat.mod_le ..).trans (Nat.le_of_lt_succ (mem_range.mp hvX))
    have hres (j : ℕ) : d ∣ i*j+2 ↔ Nat.mod j d = r := by
      constructor
      · intro hj
        have hm := (Nat.modEq_zero_iff_dvd.mpr hj).trans (Nat.modEq_zero_iff_dvd.mpr hvD).symm
        exact Nat.ModEq.cancel_left_of_coprime hic.symm (hm.add_right_cancel' 2)
      · intro hj
        have hm : Nat.ModEq d j v := hj
        exact Nat.modEq_zero_iff_dvd.mp (((hm.mul_left i).add_right 2).trans (Nat.modEq_zero_iff_dvd.mpr hvD))
    let K := (X/i-r)/d+1
    have he : s = (range K).image (fun t => r+d*t) := by
      ext j
      constructor
      · intro hj
        obtain ⟨hjX,hjD⟩ := mem_filter.mp hj
        have hmod := (hres j).mp hjD
        have hsplit : r+d*(j/d)=j := by rw [←hmod]; exact Nat.mod_add_div _ _
        have hsub : d*(j/d) ≤ X/i-r := by have hx := mem_range.mp hjX; omega
        have hK : j/d ≤ (X/i-r)/d := (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])
        exact mem_image.mpr ⟨j/d,mem_range.mpr (Nat.lt_succ_of_le hK),hsplit⟩
      · intro hj
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
        have hh : t ≤ (X/i-r)/d := Nat.le_of_lt_succ (mem_range.mp ht)
        have hsub := (Nat.le_div_iff_mul_le hd).mp hh
        rw [mul_comm t d] at hsub
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), (hres _).mpr ?_⟩
        exact (Nat.add_mul_mod_self_left r d t).trans (Nat.mod_eq_of_lt hr)
    have hinj : Function.Injective (fun t : ℕ => r+d*t) := by
      intro v w heq
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel heq)
    have heq : progressionSum X i d θ =
        ∑ j ∈ range K, RealPhase.phase ((θ*(i*d:ℕ))*(0+(j:ℝ))+θ*(i*r:ℕ)) := by
      change (∑ j ∈ s, _) = _
      rw [he,sum_image hinj.injOn]
      apply sum_congr rfl
      intro j _
      congr 1
      push_cast
      ring
    have hK : (K:ℝ) ≤ ((2*X:ℕ):ℝ)/(i*d:ℕ) := by
      have hstep : K ≤ X/(i*d)+1 := Nat.succ_le_succ (by
        rw [←Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right (Nat.sub_le ..))
      have hlen : X/(i*d)+1 ≤ (2*X)/(i*d) := by
        apply (Nat.le_div_iff_mul_le (Nat.mul_pos hi hd)).mpr
        rw [Nat.add_mul,one_mul]
        have := Nat.div_mul_le_self X (i*d)
        omega
      exact (by exact_mod_cast hstep.trans hlen : (K:ℝ) ≤ ((2*X/(i*d):ℕ):ℝ)).trans Nat.cast_div_le
    rw [heq]
    exact (RealPhase.norm_sum_shift_phase_le_envelope _ _ 0 K).trans
      (RealTypeI.geometric_envelope_le_truncated_real _ _ _ hK)
  · have he := not_nonempty_iff_eq_empty.mp hs
    change ‖∑ j ∈ s, _‖ ≤ _
    simpa only [he,sum_empty,norm_zero] using h0

/-- Here the inner variable ranges over the actual shifted residue class.
The level bounds the product of the inner prime-sum factor and the sieve divisor. -/
def typeISum (X A : ℕ) (w : ℕ → ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ l ∈ Ioc 0 A, ∑ d ∈ l.divisors.filter (fun d => ¬2 ∣ d),
    w (l/d) d * progressionSum X (l/d) d θ

theorem typeI_minor (X A : ℕ) (hA : A ≤ X) (w : ℕ → ℕ → ℂ) (hw : ∀ i d, ‖w i d‖ ≤ 1)
    (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q) (hcop : IsCoprime a (q:ℤ))
    (happrox : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) :
    ‖typeISum X A w θ‖^2 ≤ (2*(X:ℝ)*(harmonic A:ℝ)^4)*RealTypeI.hyperbolicCost (2*X) A q := by
  let cap := fun l : ℕ => ((2*X:ℕ):ℝ)/l
  let g := fun l : ℕ => truncatedInv (cap l) (intDistance (θ*l))
  have hg (l : ℕ) : 0 ≤ g l := truncatedInv_nonneg (by dsimp [cap]; positivity) (intDistance_nonneg _)
  have hnorm : ‖typeISum X A w θ‖ ≤ ∑ l ∈ Ioc 0 A, (l.divisors.card:ℝ)*g l := by
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro l hl
    have hlp := (mem_Ioc.mp hl).1
    have hlX := (mem_Ioc.mp hl).2.trans hA
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _d ∈ l.divisors.filter (fun d => ¬2 ∣ d), g l := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hdv,hod⟩ := mem_filter.mp hd
        have hdvd := (Nat.mem_divisors.mp hdv).1
        have hd0 := Nat.pos_of_dvd_of_pos hdvd hlp
        have hi := Nat.div_pos (Nat.le_of_dvd hlp hdvd) hd0
        have he := Nat.div_mul_cancel hdvd
        have hbound := progression_bound X (l/d) d hi hd0 hod (he.le.trans hlX) θ
        rw [he] at hbound
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul (hw (l/d) d) hbound (norm_nonneg _) zero_le_one
      _ ≤ ∑ _d ∈ l.divisors, g l :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => hg l)
      _ = _ := by simp
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul (Ioc 0 A)
    (r:=fun l : ℕ => (l.divisors.card:ℝ)*g l) (f:=fun l => (l.divisors.card:ℝ)^2*cap l) (g:=g)
    (fun l _ => mul_nonneg (sq_nonneg _) (by dsimp [cap]; positivity)) (fun l _ => hg l) (by
      intro l _
      have h := mul_le_mul_of_nonneg_right (truncatedInv_le_cap (cap l) (intDistance (θ*l))) (hg l)
      rw [mul_pow,pow_two (g l),mul_assoc]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _))
  have hweight : (∑ l ∈ Ioc 0 A, (l.divisors.card:ℝ)^2*cap l) ≤ 2*(X:ℝ)*(harmonic A:ℝ)^4 := by
    have he : Ioc 0 A = Icc 1 A := by ext l; simp only [mem_Icc,mem_Ioc]; omega
    rw [he]
    calc
      _ ≤ (2*(X:ℝ))*∑ l ∈ Icc 1 A, (divisorMultiplicity 4 l:ℝ)/l := by
        rw [mul_sum]
        apply sum_le_sum
        intro l _
        have hl : (l.divisors.card:ℝ)^2 ≤ (divisorMultiplicity 4 l:ℝ) := by
          exact_mod_cast DivisorSquareMean.card_divisors_sq_le_zeta_four l
        calc
          _ ≤ (divisorMultiplicity 4 l:ℝ)*cap l :=
            mul_le_mul_of_nonneg_right hl (by dsimp [cap]; positivity)
          _ = _ := by dsimp [cap]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_divisorMultiplicity_reciprocal_le ..) (by positivity)
  have hcost := VaughanHyperbolic.sum_variable_reciprocal_Ioc_le θ a q hq hcop happrox (2*X) A
  push_cast at hcost ⊢
  apply (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (hcs.trans ?_)
  exact mul_le_mul hweight (by simpa only [g,cap,Nat.cast_mul,Nat.cast_ofNat] using hcost)
    (sum_nonneg (fun l _ => hg l)) (by positivity)

theorem typeI_minor_saving (X A : ℕ) (hX : 0 < X) (hA : A ≤ X) (w : ℕ → ℕ → ℂ)
    (hw : ∀ i d, ‖w i d‖ ≤ 1) (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q:ℤ)) (happrox : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2)
    (Y : ℝ) (hY : 1 ≤ Y) (hleft : Y ≤ q) (hright : (q:ℝ) ≤ X/Y) (hlevel : (A:ℝ) ≤ X/Y) :
    ‖typeISum X A w θ‖^2 ≤ 64*(X:ℝ)^2*(harmonic A:ℝ)^4*(1+Real.log (4*(X:ℝ)))/Y := by
  have hY0 : 0<Y := by linarith
  have hqX : q ≤ X := by
    exact_mod_cast hright.trans (div_le_self (Nat.cast_nonneg X) hY)
  have hc := VaughanHyperbolic.hyperbolicCost_min_le (2*X) A q (by omega) hq (by omega)
  rw [min_eq_left (by omega : A ≤ 2*X)] at hc
  push_cast at hc
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hlog : 0 ≤ 1+Real.log (4*(X:ℝ)) := by
    linarith [Real.log_nonneg (show (1:ℝ) ≤ 4*X by linarith)]
  have hdiv : 2*(X:ℝ)/q ≤ 2*((X:ℝ)/Y) := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hY0 hleft
  rw [show 2*(2*(X:ℝ)) = 4*X by ring] at hc
  apply (typeI_minor X A hA w hw θ a q hq hcop happrox).trans
  calc
    _ ≤ (2*(X:ℝ)*(harmonic A:ℝ)^4)*
        (8*(2*(X:ℝ)/q+A+q)*(1+Real.log (4*(X:ℝ)))) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ (2*(X:ℝ)*(harmonic A:ℝ)^4)*(8*(4*((X:ℝ)/Y))*(1+Real.log (4*(X:ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hlog
      linarith
    _ = _ := by ring

end LongDivisors

namespace CommonModel

open Finset Filter OAI.LargePrimeGaps
open GoldbachRoughFifth (bvAPMass bvPrimeWeight bvAPMass_primePower_gap)

private def primePrefixError (d r t : ℕ) : ℝ :=
  bvAPMass bvPrimeWeight 0 t d r - (t:ℝ)/d.totient

private theorem prime_power_cost (σ : ℝ) (hσ : σ<1/2) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, (D:ℝ) ≤ (N:ℝ)^σ →
      (D:ℝ)*(Chebyshev.psi N-Chebyshev.theta N) ≤ (N:ℝ)/(Real.log N)^A := by
  have h := (isLittleO_log_rpow_rpow_atTop ((A+1:ℕ):ℝ) (sub_pos.mpr hσ)).bound
    (by norm_num : (0:ℝ)<1/2)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h, eventually_ge_atTop (2:ℕ)] with N hN htwo
  intro D hD
  have hNpos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hlog : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  change ‖(Real.log (N:ℝ))^((A+1:ℕ):ℝ)‖ ≤ (1/2)*‖(N:ℝ)^(1/2-σ)‖ at hN
  rw [Real.rpow_natCast,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hN
  apply (le_div_iff₀ (pow_pos hlog _)).mpr
  calc
    _ ≤ (N:ℝ)^σ*(2*Real.sqrt N*Real.log N)*(Real.log N)^A :=
      mul_le_mul_of_nonneg_right (mul_le_mul hD (Chebyshev.psi_sub_theta_le hN1)
        (sub_nonneg.mpr (Chebyshev.theta_le_psi _)) (by positivity)) (by positivity)
    _ = (2*((N:ℝ)^σ*(N:ℝ)^(1/2:ℝ)))*(Real.log N)^(A+1) := by rw [pow_succ,← Real.sqrt_eq_rpow]; ring
    _ ≤ (2*((N:ℝ)^σ*(N:ℝ)^(1/2:ℝ)))*((1/2)*(N:ℝ)^(1/2-σ)) :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    _ = _ := by
      calc _ = ((N:ℝ)^σ*(N:ℝ)^(1/2:ℝ))*(N:ℝ)^(1/2-σ) := by ring
           _ = _ := by rw [←Real.rpow_add hNpos,←Real.rpow_add hNpos,show σ+1/2+(1/2-σ)=1 by ring,Real.rpow_one]

private theorem log_prime_classes (σ : ℝ) (hσ : σ<1/2) (A : ℕ) (hA : 0<A) :
    ∃ K : ℝ, 0<K ∧ ∃ T : ℕ, ∀ t : ℕ, T≤t → ∀ S : Finset ℕ,
      S ⊆ Icc 1 ⌊(t:ℝ)^σ⌋₊ → ∀ r : ℕ → ℕ,
      (∀ d ∈ S, (r d).Coprime d) →
      ∑ d ∈ S, |primePrefixError d (r d) t| ≤ K*t/(Real.log t)^A := by
  obtain ⟨M,hM,hm⟩ := roughFifthBVSubHalf σ (A:ℝ) hσ (by exact_mod_cast hA)
  refine ⟨M+1,by positivity, eventually_atTop.mp ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hm,
    prime_power_cost σ hσ A, eventually_ge_atTop (2:ℕ)] with t hb hpp ht
  intro S hS r hr
  let D := ⌊(t:ℝ)^σ⌋₊
  have hcard : S.card ≤ D := (card_le_card hS).trans_eq (by simp [Nat.card_Icc,D])
  have bound (d : ℕ) (hd : d ∈ S) :
      |primePrefixError d (r d) t| ≤ (endpointError t d:ℝ)+(Chebyshev.psi t-Chebyshev.theta t) := by
    have hd₀ : 0<d := (mem_Icc.mp (hS hd)).1
    have he := endpointClassError_le t (Nat.mod_lt (r d) hd₀)
      (show (Nat.mod (r d) d).Coprime d by change (Nat.mod (r d) d).gcd d = 1; exact (Nat.gcd_rec d (r d)).symm.trans (hr d hd).symm)
    have hg := bvAPMass_primePower_gap (x:=0) (y:=t) (N:=t) le_rfl d (r d)
    change |bvAPMass ArithmeticFunction.vonMangoldt 0 t d (r d) - (t:ℝ)/d.totient| ≤ _ at he
    unfold primePrefixError
    exact (abs_sub_le _ (bvAPMass ArithmeticFunction.vonMangoldt 0 t d (r d)) _).trans
      (by rw [abs_sub_comm (bvAPMass bvPrimeWeight ..), abs_of_nonneg hg.1]; linarith [he,hg.2])
  have hsum := sum_le_sum bound
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hsum
  have hmain := (sum_le_sum_of_subset_of_nonneg hS (fun d _ _ => (endpointError t d).coe_nonneg)).trans hb
  have hcost := (mul_le_mul_of_nonneg_right (show (S.card:ℝ)≤D by exact_mod_cast hcard)
    (sub_nonneg.mpr (Chebyshev.theta_le_psi _))).trans
    (hpp D (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  have hlog : 0≤Real.log (t:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤t by omega))
  rw [Real.rpow_neg hlog, Real.rpow_natCast] at hmain
  exact hsum.trans ((add_le_add hmain hcost).trans_eq (by ring))

private theorem abel_decreasing (f F : ℕ → ℝ) {l u : ℕ} (h : l<u) :
    ∑ k ∈ Ioc l u, f k*(F k-F (k-1)) =
      f u*F u - f (l+1)*F l + ∑ k ∈ Ioc l (u-1), (f k-f (k+1))*F k := by
  induction u, h using Nat.le_induction with
  | base => simp [mul_sub]
  | succ u hu ih =>
    rw [sum_Ioc_succ_top (by omega : l≤u)]
    simp only [Nat.add_sub_cancel]
    have hs := sum_Ioc_succ_top (by omega : l≤u-1) (fun k => (f k-f (k+1))*F k)
    rw [Nat.sub_add_cancel (by omega : 1≤u)] at hs
    rw [ih,hs]
    ring

private def invLog (k : ℕ) : ℝ := (Real.log (k:ℝ))⁻¹

private theorem invLog_decr {i j : ℕ} (hi : 2≤ i) (hij : i≤j) : invLog j ≤ invLog i := by
  apply inv_anti₀ (Real.log_pos (by exact_mod_cast (show 1< i by omega)))
  exact Real.log_le_log (by positivity) (by exact_mod_cast hij)

private theorem abs_weighted_increments (S : Finset ℕ) (F : ℕ → ℕ → ℝ) {l u : ℕ}
    (hl : 2≤l) (hu : l<u) {K : ℝ}
    (h : ∀ t ∈ Icc l u, ∑ d ∈ S, |F d t| ≤ K) :
    ∑ d ∈ S, |∑ k ∈ Ioc l u, invLog k*(F d k-F d (k-1))| ≤ 2*invLog (l+1)*K := by
  have hf {k : ℕ} (hk : 1≤k) : 0≤ invLog k :=
    inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast hk))
  let J := Ioc l (u-1)
  have diff (k : ℕ) (hk : k ∈ J) : 0≤ invLog k-invLog (k+1) :=
    sub_nonneg.mpr (invLog_decr (by have hh : l<k := (mem_Ioc.mp hk).1; omega) (by omega))
  have term (d : ℕ) :
      |∑ k ∈ Ioc l u, invLog k*(F d k-F d (k-1))| ≤
        invLog u*|F d u|+invLog (l+1)*|F d l|+
        ∑ k ∈ J,(invLog k-invLog (k+1))*|F d k| := by
    rw [abel_decreasing _ _ hu]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · simpa only [abs_mul,abs_of_nonneg (hf (by omega : 1≤u)),abs_of_nonneg (hf (by omega : 1≤l+1))] using
        abs_sub (invLog u*F d u) (invLog (l+1)*F d l)
    · apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro k hk
      rw [abs_mul,abs_of_nonneg (diff k hk)]
  have hh := sum_le_sum (s:=S) (fun d _ => term d)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_comm (s:=S) (t:=J)] at hh
  simp_rw [←mul_sum] at hh
  have hJ : (∑ k ∈ J,(invLog k-invLog (k+1)) * ∑ d ∈ S, |F d k|) ≤
      (∑ k ∈ J,(invLog k-invLog (k+1)))*K := by
    rw [sum_mul]; apply sum_le_sum; intro k hk
    exact mul_le_mul_of_nonneg_left (h k (mem_Icc.mpr (by have hh : l<k ∧ k≤u-1 := mem_Ioc.mp hk; omega))) (diff k hk)
  have ht : ∑ k ∈ J, (invLog k-invLog (k+1)) = invLog (l+1)-invLog u := by
    dsimp only [J]
    rw [←Ico_add_one_add_one_eq_Ioc,Nat.sub_add_cancel (by omega : 1≤u)]
    simpa only [neg_sub_neg] using sum_Ico_sub (fun k => -invLog k) (by omega : l+1≤u)
  rw [ht] at hJ
  refine hh.trans ?_
  have hb := add_le_add (mul_le_mul_of_nonneg_left (h u (mem_Icc.mpr ⟨hu.le,le_rfl⟩)) (hf (by omega : 1≤u)))
    (mul_le_mul_of_nonneg_left (h l (mem_Icc.mpr ⟨le_rfl,hu.le⟩)) (hf (by omega : 1≤l+1)))
  linarith only [add_le_add hb hJ]

/-- The discrete logarithmic integral for unweighted prime counts. -/
def smoothPrime (l u : ℕ) : ℝ := ∑ k ∈ Ioc l u, invLog k

def primeClass (l u d r : ℕ) : ℝ :=
  (((Ioc l u).filter (fun k => k.Prime ∧ Nat.ModEq d k r)).card:ℝ)

private theorem deweight (d r l u : ℕ) (hl : 2≤l) :
    primeClass l u d r - smoothPrime l u / d.totient =
      ∑ k ∈ Ioc l u, invLog k*(primePrefixError d r k-primePrefixError d r (k-1)) := by
  have inc (j : ℕ) : primePrefixError d r (j+1) - primePrefixError d r j =
      (if Nat.ModEq d (j+1) r then bvPrimeWeight (j+1) else 0) - (d.totient:ℝ)⁻¹ := by
    unfold primePrefixError bvAPMass
    simp only [sum_filter,sum_Ioc_succ_top (Nat.zero_le _),Nat.cast_add,Nat.cast_one,Nat.ModEq]
    ring
  unfold primeClass smoothPrime
  rw [←sum_boole, sum_div, ←sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := (mem_Ioc.mp hk).1; omega : k≠0)
  have hlog : Real.log ((j+1:ℕ):ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast
    (show 1<j+1 by have := (mem_Ioc.mp hk).1; omega))).ne'
  change (if (j+1).Prime ∧ Nat.ModEq d (j+1) r then (1:ℝ) else 0) - invLog (j+1)/d.totient =
    invLog (j+1)*(primePrefixError d r (j+1)-primePrefixError d r j)
  rw [inc,bvPrimeWeight,invLog,mul_sub,div_eq_mul_inv]
  congr 1
  push_cast at hlog
  by_cases hp : (j+1).Prime <;> by_cases hd : Nat.ModEq d (j+1) r <;> simp [hp,hd,hlog]

/-- Averaged replacement of the actual prime count by its reduced-class main
term, valid on all subintervals above the lower cutoff. -/
theorem prime_class_replacement_level (σ : ℝ) (hσ₀ : 0≤σ) (hσ : σ<1/2) (A : ℕ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, 2≤T ∧ ∀ Y l u : ℕ, T≤Y → Y≤l →
      ∀ S : Finset ℕ, S ⊆ Icc 1 ⌊(Y:ℝ)^σ⌋₊ → ∀ r : ℕ → ℕ,
      (∀ d ∈ S, (r d).Coprime d) →
      ∑ d ∈ S, |primeClass l u d (r d)-smoothPrime l u/d.totient| ≤ C*u/(Real.log Y)^A := by
  obtain ⟨K,hK,T,ht⟩ := log_prime_classes σ hσ A hA
  have hpos : 0< invLog 2 := inv_pos.mpr (Real.log_pos (by norm_num))
  refine ⟨2*invLog 2*K,by positivity,max 2 T,le_max_left ..,?_⟩
  intro Y l u hY hl S hS r hr
  have hY2 : 2≤Y := by omega
  have hlog : 0<Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  by_cases hu : l<u
  · simp_rw [deweight _ _ _ _ (hY2.trans hl)]
    have hb (t : ℕ) (ht' : t ∈ Icc l u) :
        ∑ d ∈ S, |primePrefixError d (r d) t| ≤ K*u/(Real.log Y)^A := by
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp ht'
      have hYt : Y≤t := hl.trans hlo
      have hin := hS.trans (Icc_subset_Icc_right (Nat.floor_mono
        (Real.rpow_le_rpow (Nat.cast_nonneg Y) (show (Y:ℝ)≤(t:ℝ) by exact_mod_cast hYt) hσ₀)))
      refine (ht t (by omega) S hin r hr).trans ?_
      apply div_le_div₀ (by positivity) (by gcongr) (pow_pos hlog _)
      exact pow_le_pow_left₀ hlog.le (Real.log_le_log (by positivity) (by exact_mod_cast hYt)) _
    exact (abs_weighted_increments S (fun d => primePrefixError d (r d)) (hY2.trans hl) hu hb).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (invLog_decr (by decide : 2≤2) (by omega : 2≤l+1)) (by norm_num : (0:ℝ)≤2))
        (by positivity)).trans_eq (by ring))
  · simp [primeClass,smoothPrime,Ioc_eq_empty_of_le (by omega : u≤l)]
    positivity

theorem prime_class_replacement (A : ℕ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, 2≤T ∧ ∀ Y l u : ℕ, T≤Y → Y≤l →
      ∀ S : Finset ℕ, S ⊆ Icc 1 ⌊(Y:ℝ)^(9/20:ℝ)⌋₊ → ∀ r : ℕ → ℕ,
      (∀ d ∈ S, (r d).Coprime d) →
      ∑ d ∈ S, |primeClass l u d (r d)-smoothPrime l u/d.totient| ≤ C*u/(Real.log Y)^A :=
  prime_class_replacement_level (9/20) (by norm_num) (by norm_num) A hA

open SwitchedArcs

private def pairSet (X lo hi y : ℕ) : Finset ℕ := (Icc 1 X).filter (primePair lo hi y)

private def lastLower (L m : ℕ) := max (L/m) (largerFactor m-1)

/-- The last prime ranges over an interval once its two smallest factors are fixed.
Both the exact ordering and the endpoints of the product window are retained. -/
def smoothTriple (L X lo hi y : ℕ) : ℝ :=
  ∑ m ∈ pairSet X lo hi y, smoothPrime (lastLower L m) (X/m)

def tripleClass (L X lo hi y d r : ℕ) : ℝ :=
  (((Ioc L X).filter (fun n => ChenSieve.triple lo hi y n ∧ Nat.ModEq d n r)).card:ℝ)

private def dividedClass (d m r : ℕ) : ℕ := ((r:ZMod d)*(m:ZMod d)⁻¹).val

private theorem divided_coprime {d m r : ℕ} (hm : m.Coprime d) (hr : r.Coprime d) :
    (dividedClass d m r).Coprime d :=
  ZMod.val_coe_unit_coprime (ZMod.unitOfCoprime r hr * (ZMod.unitOfCoprime m hm)⁻¹)

private theorem divide_class {d m : ℕ} (hd : 0<d) (hm : m.Coprime d) (r c : ℕ) :
    Nat.ModEq d (c*m) r ↔ Nat.ModEq d c (dividedClass d m r) := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [←ZMod.natCast_eq_natCast_iff,←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,
    dividedClass,ZMod.natCast_zmod_val]
  have he := ZMod.coe_mul_inv_eq_one m hm
  constructor
  · intro h; rw [←h,mul_assoc,he,mul_one]
  · intro h; rw [h,mul_assoc,mul_comm ((m:ZMod d)⁻¹),he,mul_one]

private theorem pair_unit {m lo hi y d : ℕ} (hp : primePair lo hi y m) (hd : 0<d)
    (hdlo : d≤lo) : m.Coprime d := by
  obtain ⟨ha,hb,hlo,_,hab,_⟩ := hp
  have unit {p : ℕ} (h : p.Prime) (hlt : d<p) : p.Coprime d :=
    h.coprime_iff_not_dvd.mpr (fun hv => (not_le_of_gt hlt) (Nat.le_of_dvd hd hv))
  have h := (unit ha (hdlo.trans_lt hlo)).mul_left (unit hb ((hdlo.trans_lt hlo).trans_le hab))
  rwa [show m.minFac*largerFactor m=m from Nat.mul_div_cancel' (Nat.minFac_dvd _)] at h

private theorem triple_rows_mass (L X lo hi y d r : ℕ) (hd : 0<d) (hlo : d≤lo) :
    tripleClass L X lo hi y d r = ∑ m ∈ pairSet X lo hi y,
      primeClass (lastLower L m) (X/m) d (dividedClass d m r) := by
  let θ := fun n : ℕ => if L<n ∧ Nat.ModEq d n r then (1:ℝ) else 0
  have hvals : tripleClass L X lo hi y d r = ∑ n ∈ tripleValues X lo hi y 1 X 1 X, θ n := by
    rw [full_triple_values,show θ = (fun n => if L<n ∧ Nat.ModEq d n r then (1:ℝ) else 0) from rfl,sum_boole]
    unfold tripleClass
    congr 2
    ext n
    simp only [mem_filter,mem_Ioc,mem_Icc]
    constructor
    · rintro ⟨⟨hl,hx⟩,ht,hr⟩
      exact ⟨⟨⟨by omega,hx⟩,ht⟩,hl,hr⟩
    · rintro ⟨⟨⟨_,hx⟩,ht⟩,hl,hr⟩
      exact ⟨⟨hl,hx⟩,ht,hr⟩
  rw [hvals,tripleValues,sum_image (tripleRows_prod_injective ..),tripleRows,sum_filter,sum_product,sum_comm]
  apply sum_congr rfl
  intro m hm
  obtain ⟨hmI,hp⟩ := mem_filter.mp hm
  obtain ⟨hmpos,hmX⟩ := mem_Icc.mp hmI
  have hunit := pair_unit hp hd hlo
  let l := lastLower L m
  let u := X/m
  have hset : (Icc 1 X).filter (fun c => (c.Prime ∧ largerFactor m≤c ∧ c*m≤X) ∧
      (L<c*m ∧ Nat.ModEq d (c*m) r)) =
      (Ioc l u).filter (fun c => c.Prime ∧ Nat.ModEq d c (dividedClass d m r)) := by
    ext c
    have hb := hp.2.1.pos
    have hcX : u≤X := Nat.div_le_self ..
    simp only [mem_filter,mem_Icc,mem_Ioc,l,u,lastLower,max_lt_iff,
      Nat.div_lt_iff_lt_mul hmpos,Nat.le_div_iff_mul_le hmpos, divide_class hd hunit]
    constructor
    · rintro ⟨⟨_,_⟩,⟨hpr,hb',hc'⟩,hl,hr⟩
      exact ⟨⟨⟨hl,by omega⟩,hc'⟩,hpr,hr⟩
    · rintro ⟨⟨⟨hl,hb'⟩,hc'⟩,hpr,hr⟩
      have hcu : c≤u := (Nat.le_div_iff_mul_le hmpos).mpr hc'
      exact ⟨⟨hpr.pos,hcu.trans hcX⟩,⟨hpr,by omega,hc'⟩,hl,hr⟩
  change (∑ c ∈ Icc 1 X, if c.Prime ∧ largerFactor m≤c ∧ c*m≤X then θ (c*m) else 0) = _
  dsimp only [θ]
  simp_rw [←ite_and]
  rw [sum_boole,hset]
  rfl

/-- The switched count has the same inverse-totient factor on every reduced
class as the prime count. The sum includes every admissible ordered triple. -/
theorem triple_class_replacement (A : ℕ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, 2≤T ∧ ∀ Y L X lo hi y : ℕ, T≤Y → Y≤y →
      ∀ S : Finset ℕ, S ⊆ Icc 1 (min lo ⌊(Y:ℝ)^(9/20:ℝ)⌋₊) → ∀ r : ℕ → ℕ,
      (∀ d ∈ S, (r d).Coprime d) →
      ∑ d ∈ S, |tripleClass L X lo hi y d (r d)-smoothTriple L X lo hi y/d.totient| ≤
        C*(X:ℝ)*(harmonic X:ℝ)/(Real.log Y)^A := by
  obtain ⟨C,hC,T,hT,hprime⟩ := prime_class_replacement A hA
  refine ⟨C,hC,T,hT,?_⟩
  intro Y L X lo hi y hY hy S hS r hr
  let P := pairSet X lo hi y
  let E := fun m d => primeClass (lastLower L m) (X/m) d (dividedClass d m (r d)) -
      smoothPrime (lastLower L m) (X/m)/d.totient
  have hd {d : ℕ} (h : d ∈ S) := mem_Icc.mp (hS h)
  have hb (m : ℕ) (hm : m ∈ P) : ∑ d ∈ S, |E m d| ≤ C*(X/m:ℕ)/(Real.log Y)^A := by
    obtain ⟨hmI,hp⟩ := mem_filter.mp hm
    have hlo : Y≤lastLower L m := le_trans (by have := hp.2.2.2.2.2; omega : Y≤largerFactor m-1) (le_max_right ..)
    refine hprime Y _ _ hY hlo S (hS.trans (Icc_subset_Icc_right (min_le_right ..))) _ ?_
    intro d h
    exact divided_coprime (pair_unit hp (hd h).1 ((hd h).2.trans (min_le_left ..))) (hr d h)
  have point (d : ℕ) (h : d ∈ S) : tripleClass L X lo hi y d (r d)-
      smoothTriple L X lo hi y/d.totient = ∑ m ∈ P,E m d := by
    rw [triple_rows_mass _ _ _ _ _ _ _ (hd h).1 ((hd h).2.trans (min_le_left ..))]
    simp only [smoothTriple,sum_div,←sum_sub_distrib,P,E]
  have har : ∑ m ∈ P, (m:ℝ)⁻¹ ≤ (harmonic X:ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    simp only [Rat.cast_inv,Rat.cast_natCast]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun m _ _ => by positivity)
  have hlog : 0<Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  calc
    _ ≤ ∑ d ∈ S, ∑ m ∈ P, |E m d| := sum_le_sum (fun d h => by rw [point d h]; exact abs_sum_le_sum_abs ..)
    _ = ∑ m ∈ P, ∑ d ∈ S, |E m d| := sum_comm
    _ ≤ ∑ m ∈ P, C*(X/m:ℕ)/(Real.log Y)^A := sum_le_sum hb
    _ ≤ ∑ m ∈ P, (C*X/(Real.log Y)^A)*(m:ℝ)⁻¹ := by
      apply sum_le_sum; intro m _
      calc _ ≤ C*((X:ℝ)/m)/(Real.log Y)^A := by gcongr; exact Nat.cast_div_le
           _ = _ := by ring
    _ ≤ _ := by rw [←mul_sum]; apply (mul_le_mul_of_nonneg_left har (by positivity)).trans_eq; ring

/-- The two unsieved inputs left after removing the main divisor weights. -/
def arithmeticCore (α β : ℝ) (z y k : ℕ) : ℝ :=
  α*(if k.Prime then 1 else 0) - β*ChenSieve.tripleLoss z y (k+2)

def archMass (α β : ℝ) (z y L X : ℕ) : ℝ :=
  α*smoothPrime L X - β*(smoothTriple (L+2) (X+2) z y y/2 +
    smoothTriple (L+2) (X+2) y (X+2) y)

private theorem triple_upper {lo y n X : ℕ} (hn : n≤X) :
    ChenSieve.triple lo n y n ↔ ChenSieve.triple lo X y n := by
  constructor <;> rintro ⟨a,b,c,ha,hb,hc,hl,hh,hab,hy,hbc,he⟩
  · exact ⟨a,b,c,ha,hb,hc,hl,hh.trans hn,hab,hy,hbc,he⟩
  · have h := (Nat.le_mul_of_pos_right a hb.pos).trans (Nat.le_mul_of_pos_right (a*b) hc.pos)
    exact ⟨a,b,c,ha,hb,hc,hl,he ▸ h,hab,hy,hbc,he⟩

private theorem shifted_class (L X d r : ℕ) (P : ℕ → Prop) :
    (((Ioc L X).filter (fun k => Nat.ModEq d k r ∧ P (k+2))).card:ℝ) =
      (((Ioc (L+2) (X+2)).filter (fun k => P k ∧ Nat.ModEq d k (r+2))).card:ℝ) := by
  congr 1
  apply card_bij (fun k _ => k+2)
  · intro k hk
    obtain ⟨h,hr,hP⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by have := mem_Ioc.mp h; omega),hP,hr.add_right 2⟩
  · intro _ _ _ _ _; omega
  · intro n hn
    obtain ⟨h,hP,hr⟩ := mem_filter.mp hn
    obtain ⟨hl,hx⟩ := mem_Ioc.mp h
    have he : n-2+2=n := by omega
    have hr' : Nat.ModEq d (n-2+2) (r+2) := he ▸ hr
    exact ⟨n-2,mem_filter.mpr ⟨mem_Ioc.mpr (by omega),Nat.ModEq.add_right_cancel (Nat.ModEq.refl 2) hr',he ▸ hP⟩,he⟩

private theorem core_class (α β : ℝ) (z y L X d r : ℕ) :
    ∑ k ∈ (Ioc L X).filter (fun k => Nat.ModEq d k r), arithmeticCore α β z y k =
      α*primeClass L X d r - β*(tripleClass (L+2) (X+2) z y y d (r+2)/2 +
        tripleClass (L+2) (X+2) y (X+2) y d (r+2)) := by
  let S := (Ioc L X).filter (fun k => Nat.ModEq d k r)
  have hc (P : ℕ → Prop) : (∑ k ∈ S,if P (k+2) then (1:ℝ) else 0) =
      (((Ioc (L+2) (X+2)).filter (fun n => P n ∧ Nat.ModEq d n (r+2))).card:ℝ) := by
    dsimp only [S]
    rw [sum_boole,filter_filter]
    exact shifted_class L X d r P
  have hp : (∑ k ∈ S, if k.Prime then (1:ℝ) else 0) = primeClass L X d r := by
    dsimp only [S]
    rw [sum_boole,filter_filter,primeClass]
    simp only [and_comm]
  have ht (k : ℕ) (hk : k ∈ S) : ChenSieve.tripleLoss z y (k+2) =
      (if ChenSieve.triple z y y (k+2) then (1:ℝ) else 0)/2 +
      (if ChenSieve.triple y (X+2) y (k+2) then 1 else 0) := by
    have hx := (mem_Ioc.mp (mem_filter.mp hk).1).2
    rw [ChenSieve.tripleLoss, triple_upper (lo:=y) (y:=y) (by omega : k+2≤X+2)]
    split_ifs <;> ring
  change (∑ k ∈ S, (α*(if k.Prime then 1 else 0)-β*ChenSieve.tripleLoss z y (k+2))) = _
  rw [sum_sub_distrib,←mul_sum,←mul_sum,hp, sum_congr rfl ht, sum_add_distrib,←sum_div,
    hc (ChenSieve.triple z y y),hc (ChenSieve.triple y (X+2) y)]
  rfl

/-- The prime term and both switched terms have one reduced-class density.
Translations are made before taking absolute values. -/
theorem signed_class_replacement (A : ℕ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, 2≤T ∧ ∀ Y L X z y : ℕ, T≤Y → Y≤L → Y≤y → z≤y →
      ∀ S : Finset ℕ, S ⊆ Icc 1 (min z ⌊(Y:ℝ)^(9/20:ℝ)⌋₊) → ∀ r : ℕ → ℕ,
      (∀ d ∈ S, (r d).Coprime d ∧ (r d+2).Coprime d) →
      ∀ α β : ℝ, ∑ d ∈ S, |(∑ k ∈ (Ioc L X).filter (fun k => Nat.ModEq d k (r d)),
        arithmeticCore α β z y k)-archMass α β z y L X/d.totient| ≤
        C*(|α|+|β|)*(X+2:ℕ)*(1+(harmonic (X+2):ℝ))/(Real.log Y)^A := by
  obtain ⟨K,hK,T,hT,hp⟩ := prime_class_replacement A hA
  obtain ⟨B,hB,V,hV,ht⟩ := triple_class_replacement A hA
  refine ⟨K+2*B,by positivity,max T V,by omega,?_⟩
  intro Y L X z y hY hl hy hz S hS r hr α β
  let a := fun d => primeClass L X d (r d)-smoothPrime L X/d.totient
  let b := fun d => tripleClass (L+2) (X+2) z y y d (r d+2)-smoothTriple (L+2) (X+2) z y y/d.totient
  let c := fun d => tripleClass (L+2) (X+2) y (X+2) y d (r d+2)-smoothTriple (L+2) (X+2) y (X+2) y/d.totient
  let H : ℝ := harmonic (X+2)
  let J := ((X+2:ℕ):ℝ)*(1+H)/(Real.log Y)^A
  have hlog : 0<Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  have hH : 0≤H := OAI.Problem337.DivisorSquareMean.real_harmonic_nonneg _
  have hJ : 0≤J := by dsimp [J]; positivity
  have ha : ∑ d ∈ S, |a d| ≤ K*J := by
    refine (hp Y L X (by omega) hl S (hS.trans (Icc_subset_Icc_right (min_le_right ..))) r
      (fun d h => (hr d h).1)).trans ?_
    dsimp only [J]
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    nlinarith [mul_nonneg (by positivity : 0≤K*((X:ℝ)+2)) hH]
  have hsim (v w : ℕ) (hv : z≤v) : ∑ d ∈ S,
      |tripleClass (L+2) (X+2) v w y d (r d+2)-smoothTriple (L+2) (X+2) v w y/d.totient| ≤ B*J := by
    have hsub := hS.trans (Icc_subset_Icc_right (min_le_min_right _ hv))
    refine (ht Y (L+2) (X+2) v w y (by omega) hy S hsub (fun d => r d+2) (fun d h => (hr d h).2)).trans ?_
    dsimp only [J]
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    change B * ((X+2:ℕ):ℝ)*H ≤ B*(((X+2:ℕ):ℝ)*(1+H))
    nlinarith only [mul_nonneg hB.le (Nat.cast_nonneg (α:=ℝ) (X+2))]
  have hmain (d : ℕ) : |(∑ k ∈ (Ioc L X).filter (fun k => Nat.ModEq d k (r d)),
      arithmeticCore α β z y k)-archMass α β z y L X/d.totient| ≤
      |α| *|a d| + |β| *(|b d|/2+|c d|) := by
    rw [core_class,show α*primeClass L X d (r d)-β*(tripleClass (L+2) (X+2) z y y d (r d+2)/2+
      tripleClass (L+2) (X+2) y (X+2) y d (r d+2))-archMass α β z y L X/d.totient =
      α*a d-β*(b d/2+c d) by dsimp only [a,b,c,archMass]; ring]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] using abs_add_le (b d/2) (c d)
  refine (sum_le_sum (s:=S) (fun d _ => hmain d)).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_add_distrib,←sum_div]
  have Hb : ∑ d ∈ S, |b d| ≤ B*J := hsim z y le_rfl
  have Hc : ∑ d ∈ S, |c d| ≤ B*J := hsim y (X+2) hz
  have hab := add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg α))
    (mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right Hb (by norm_num : (0:ℝ)≤2)) Hc) (abs_nonneg β))
  refine hab.trans ?_
  calc
    _ ≤ ((K+2*B)*(|α|+|β|))*J := by
      nlinarith only [mul_nonneg (mul_nonneg hK.le (abs_nonneg β)) hJ,
        mul_nonneg (mul_nonneg hB.le (abs_nonneg α)) hJ,mul_nonneg (mul_nonneg hB.le (abs_nonneg β)) hJ]
    _ = _ := by dsimp only [J,H]; ring


/-- The local factor is shared by both terms, including a periodic test on their
two reduced linear forms. -/
def localFactor {d : ℕ} [NeZero d] (u : ZMod d → ℂ) : ℂ := (∑ a, u a)/(d.totient:ℂ)

def unitPairTest {d : ℕ} [NeZero d] (u : ZMod d → ℂ) : Prop :=
  ∀ a, ‖u a‖≤1 ∧ (¬(a.val.Coprime d ∧ (a.val+2).Coprime d) → u a=0)

def archPrefix (α β : ℝ) (z y L t : ℕ) : ℝ :=
  if L<t then archMass α β z y L t else 0

def archStep (α β : ℝ) (z y L t : ℕ) : ℝ :=
  archPrefix α β z y L t - archPrefix α β z y L (t-1)

private theorem arch_telescope (α β : ℝ) (z y L t : ℕ) :
    ∑ k ∈ range (t+1), archStep α β z y L k = archPrefix α β z y L t := by
  induction t with
  | zero => simp [archStep,archPrefix]
  | succ t ih => rw [sum_range_succ,ih,archStep,Nat.add_sub_cancel]; ring

def weightedArcResidual {d : ℕ} [NeZero d] (u : ZMod d → ℂ) (f : ℕ → ℝ) (α β : ℝ) (z y L X : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ range (X+1), OAI.Problem337.RealPhase.phase (θ*k)*
    ((if L<k then u k*(f k:ℂ) else 0) -
       localFactor u*(archStep α β z y L k:ℂ))

def arcResidual {d : ℕ} [NeZero d] (u : ZMod d → ℂ) (α β : ℝ) (z y L X : ℕ) (θ : ℝ) : ℂ :=
  weightedArcResidual u (arithmeticCore α β z y) α β z y L X θ

private theorem prefix_residues {d : ℕ} [NeZero d] (u : ZMod d → ℂ) (f : ℕ → ℝ)
    (L t : ℕ) (M : ℝ) :
    (∑ k ∈ Ioc L t, u k*(f k:ℂ))-localFactor u*(M:ℂ) =
      ∑ a : ZMod d, u a * (((∑ k ∈ (Ioc L t).filter (fun k => Nat.ModEq d k a.val), f k)-M/d.totient:ℝ):ℂ) := by
  have hf := sum_fiberwise_of_maps_to (s:=Ioc L t) (t:=univ) (g:=fun k : ℕ => (k:ZMod d))
    (fun _ _ => mem_univ _) (fun k => u k*(f k:ℂ))
  have hv (a : ZMod d) (k : ℕ) : Nat.ModEq d k a.val ↔ (k:ZMod d)=a := by
    rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  rw [←hf,localFactor,div_eq_mul_inv, mul_assoc,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  simp only [hv,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_sum,mul_sub,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro k hk
    rw [(mem_filter.mp hk).2]
  · ring

private theorem weighted_arc_from_classes {d : ℕ} [NeZero d] (u : ZMod d → ℂ) (hu : unitPairTest u)
    (f : ℕ → ℝ) (α β : ℝ) (z y L X : ℕ) (θ B : ℝ) (hB : 0≤B)
    (hb : ∀ t : ℕ, L<t → t≤X → ∀ a : ZMod d, a.val.Coprime d → (a.val+2).Coprime d →
      |(∑ k ∈ (Ioc L t).filter (fun k => Nat.ModEq d k a.val), f k)-archMass α β z y L t/d.totient|≤B) :
    ‖weightedArcResidual u f α β z y L X θ‖ ≤ (1+2*Real.pi*|θ| *X)*d*B := by
  let g := fun k : ℕ => (if L<k then u k*(f k:ℂ) else 0) - localFactor u*(archStep α β z y L k:ℂ)
  have hp (t : ℕ) (ht : t≤X) : ‖∑ k ∈ range (t+1), g k‖ ≤ (d:ℝ)*B := by
    have hi : (range (t+1)).filter (fun k => L<k) = Ioc L t := by ext k; simp; omega
    dsimp only [g]
    rw [sum_sub_distrib,←sum_filter,hi,←mul_sum,←Complex.ofReal_sum,arch_telescope]
    by_cases hlt : L<t
    · rw [archPrefix,ite_eq_left hlt,prefix_residues]
      refine (norm_sum_le ..).trans ?_
      calc
        _ ≤ ∑ _a : ZMod d, B := by
          apply sum_le_sum
          intro a _
          by_cases ha : a.val.Coprime d ∧ (a.val+2).Coprime d
          · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
            exact (mul_le_of_le_one_left (abs_nonneg _) (hu a).1).trans (hb t hlt ht a ha.1 ha.2)
          · rw [(hu a).2 ha,zero_mul,norm_zero]; exact hB
        _ = (d:ℝ)*B := by simp
    · rw [Ioc_eq_empty_of_le (le_of_not_gt hlt),sum_empty,archPrefix,ite_eq_right hlt]
      simp only [Complex.ofReal_zero,mul_zero,sub_zero,norm_zero]
      exact mul_nonneg (Nat.cast_nonneg d) hB
  exact (ConductorArcs.phase_partial_sums θ g hp).trans_eq (by ring)



/-- Displaced rational arcs for the two signed inputs, with their common local
factor and a single archimedean profile. The test may include any reduced
residue mask at the arc modulus. -/
theorem signed_rational_arc (A : ℕ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, 2≤T ∧ ∀ Y L X z y : ℕ, T≤Y → Y≤L → Y≤y → z≤y →
      ∀ (d : ℕ) [NeZero d], d≤ min z ⌊(Y:ℝ)^(9/20:ℝ)⌋₊ →
      ∀ (u : ZMod d → ℂ), unitPairTest u → ∀ α β θ : ℝ,
      ‖arcResidual u α β z y L X θ‖ ≤
        (1+2*Real.pi*|θ| *X)*d*(C*(|α|+|β|)*(X+2:ℕ)*(1+(harmonic (X+2):ℝ))/(Real.log Y)^A) := by
  obtain ⟨C,hC,T,hT,hs⟩ := signed_class_replacement A hA
  refine ⟨C,hC,T,hT,?_⟩
  intro Y L X z y hY hl hy hz d _ hd u hu α β θ
  let B := fun t : ℕ => C*(|α|+|β|)*(t+2:ℕ)*(1+(harmonic (t+2):ℝ))/(Real.log Y)^A
  have hlog : 0<Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  have hB (t : ℕ) : 0≤B t := by
    dsimp [B]
    have := OAI.Problem337.DivisorSquareMean.real_harmonic_nonneg (t+2)
    positivity
  have hmono {t : ℕ} (ht : t≤X) : B t ≤ B X := by
    have h := OAI.Problem337.DivisorSquareMean.real_harmonic_mono (by omega : t+2≤X+2)
    have := OAI.Problem337.DivisorSquareMean.real_harmonic_nonneg (t+2)
    dsimp [B]; gcongr
  apply weighted_arc_from_classes u hu (arithmeticCore α β z y) α β z y L X θ (B X) (hB X)
  intro t _ ht a hr hr'
  have h := hs Y L t z y hY hl hy hz {d} (singleton_subset_iff.mpr (mem_Icc.mpr ⟨NeZero.pos d,hd⟩))
    (fun _ => a.val) (by intro e he; obtain rfl := mem_singleton.mp he; exact ⟨hr,hr'⟩) α β
  rw [sum_singleton] at h
  exact h.trans (hmono ht)

private theorem band_pointwise {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (F h : ZMod m → ℂ) (a : ZMod m) {K H : ℝ}
    (hF : ∀ b ∈ S, ‖F b‖≤K) (hh : ∀ k, ‖h k‖≤H) :
    ‖PrimeFourier.band S F h a‖ ≤ S.card*K*H := by
  let χ : AddChar (ZMod m) ℂ := ZMod.stdAddChar
  have hχ (k : ZMod m) : ‖χ k‖=1 := by
    change ‖ZMod.stdAddChar k‖=1
    rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
  let G := fun b : ZMod m => ∑ j : ZMod m, h j*χ (b*j)
  have hg (b : ZMod m) : ‖G b‖≤(m:ℝ)*H := by
    apply (norm_sum_le ..).trans
    calc _ ≤ ∑ _j : ZMod m, H := sum_le_sum (fun j _ => by simpa only [norm_mul,hχ,mul_one] using hh j)
         _ = _ := by simp
  change ‖(m:ℂ)⁻¹*(∑ b : ZMod m, (if b ∈ S then F b*G b else 0)*χ ((-a)*b))‖ ≤ _
  simp only [ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter,norm_mul,norm_inv,Complex.norm_natCast]
  have he : ‖∑ b ∈ S, F b*G b*χ ((-a)*b)‖ ≤ S.card*(K*((m:ℝ)*H)) := by
    refine (norm_sum_le ..).trans ?_
    calc _ ≤ ∑ _b ∈ S, K*((m:ℝ)*H) := by
           apply sum_le_sum
           intro b hb
           simp only [norm_mul,hχ,mul_one]
           exact mul_le_mul (hF b hb) (hg b) (norm_nonneg _) ((norm_nonneg _).trans (hF b hb))
         _ = _ := by simp
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0≤(m:ℝ)⁻¹)).trans_eq (by
    have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    field_simp)

/-- Total contribution of a family of displaced rational arcs in convolution
with any bounded test. The periodic amplitude at each rational may encode
both reduced forms, including either cubic residue restriction. -/
theorem signed_arc_convolution (A : ℕ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, 2≤T ∧ ∀ Y L X z y : ℕ, T≤Y → Y≤L → Y≤y → z≤y →
      ∀ (m : ℕ) [NeZero m] (S : Finset (ZMod m)) (d : ZMod m → ℕ) [∀ b, NeZero (d b)]
      (u : (b : ZMod m) → ZMod (d b) → ℂ) (θ : ZMod m → ℝ) (α β W : ℝ), 1≤W →
      (S.card:ℝ)≤W → |α|+|β|≤W →
      (∀ b ∈ S, d b ≤ min z ⌊(Y:ℝ)^(9/20:ℝ)⌋₊ ∧ (d b:ℝ)≤W ∧ |θ b| *X≤W ∧ unitPairTest (u b)) →
      ∀ h : ZMod m → ℂ, (∀ k, ‖h k‖≤W) → ∀ a : ZMod m,
        ‖PrimeFourier.band S (fun b => arcResidual (u b) α β z y L X (θ b)) h a‖ ≤
          C*W^5*(X+2:ℕ)*(1+(harmonic (X+2):ℝ))/(Real.log Y)^A := by
  obtain ⟨C,hC,T,hT,ht⟩ := signed_rational_arc A hA
  refine ⟨(1+2*Real.pi)*C,by positivity,T,hT,?_⟩
  intro Y L X z y hY hl hy hz m _ S d _ u θ α β W hW hS hab hf h hh a
  let V := ((X+2:ℕ):ℝ)*(1+(harmonic (X+2):ℝ))/(Real.log Y)^A
  have hlog : 0<Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  have hH := OAI.Problem337.DivisorSquareMean.real_harmonic_nonneg (X+2)
  have hV : 0≤V := by dsimp [V]; positivity
  have hW0 : 0≤W := by linarith
  have hb (b : ZMod m) (hmem : b ∈ S) :
      ‖arcResidual (u b) α β z y L X (θ b)‖ ≤ ((1+2*Real.pi)*W)*W*(C*W*V) := by
    obtain ⟨hd,hdW,hθ,hu⟩ := hf b hmem
    have hh := ht Y L X z y hY hl hy hz (d b) hd (u b) hu α β (θ b)
    refine hh.trans ?_
    have he : 1+2*Real.pi*|θ b| *X ≤ (1+2*Real.pi)*W := by
      nlinarith only [hW,mul_le_mul_of_nonneg_left hθ (by positivity : 0≤2*Real.pi)]
    have hfactor : C*(|α|+|β|)*(X+2:ℕ)*(1+(harmonic (X+2):ℝ))/(Real.log Y)^A =
        C*(|α|+|β|)*V := by dsimp [V]; ring
    rw [hfactor]
    exact mul_le_mul (mul_le_mul he hdW (Nat.cast_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab hC.le) hV) (by positivity) (by positivity)
  refine (band_pointwise S _ h a hb hh).trans ?_
  calc
    _ ≤ W*(((1+2*Real.pi)*W)*W*(C*W*V))*W := by gcongr
    _ = _ := by dsimp only [V]; ring

open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley

private theorem log_cutoff (k T : ℕ) :
    ∀ᶠ X : ℕ in atTop, let M := X+2
      let z := FareyBrun.cut M 10
      let ℓ := Real.log (M:ℝ)
      T≤z ∧ 1≤ℓ ∧ ℓ≤20*Real.log (z:ℝ) ∧ ℓ^k≤(z:ℝ)^(9/20:ℝ) := by
  have hM := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 2)
  have hp := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).comp hM
  filter_upwards [hp.eventually_ge_atTop (max 2 (T:ℝ)),
    (Real.tendsto_log_atTop.comp hM).eventually_ge_atTop 1,
    hM.eventually (eventually_log_rpow_le_rpow (k:ℝ) (by norm_num : (0:ℝ)<9/400))] with X hx hlog hsmall
  let M := X+2
  let z := FareyBrun.cut M 10
  let t := (M:ℝ)^(1/20:ℝ)
  change max 2 (T:ℝ) ≤ t at hx
  change 1 ≤ Real.log (M:ℝ) at hlog
  change (Real.log (M:ℝ))^(k:ℝ) ≤ (M:ℝ)^(9/400:ℝ) at hsmall
  have ht : 2≤t := (le_max_left ..).trans hx
  have hMpos : (0:ℝ)<M := by dsimp [M]; positivity
  have he : t^2 = (M:ℝ)^(1/10:ℝ) := by
    dsimp [t]; rw [←Real.rpow_mul_natCast hMpos.le]; norm_num
  have htZ : t≤(z:ℝ) := by
    have h := Nat.lt_floor_add_one ((M:ℝ)^(1/10:ℝ))
    change t≤(⌊(M:ℝ)^(1/10:ℝ)⌋₊:ℝ)
    nlinarith only [h,he,ht,mul_nonneg (by linarith : 0≤t-2) (by linarith : 0≤t+1)]
  dsimp only
  refine ⟨by exact_mod_cast ((le_max_right ..).trans hx).trans htZ,hlog,?_,?_⟩
  · have hl := Real.log_le_log (by linarith : 0<t) htZ
    dsimp only [t] at hl
    rw [Real.log_rpow hMpos] at hl
    linarith
  · rw [Real.rpow_natCast] at hsmall
    have hpow := Real.rpow_le_rpow (by linarith : 0≤t) htZ (by norm_num : (0:ℝ)≤9/20)
    dsimp only [t] at hpow
    rw [←Real.rpow_mul hMpos.le,show (1/20:ℝ)*(9/20)=9/400 by norm_num] at hpow
    exact hsmall.trans hpow

/-- At the actual first sifting cutoff, the combined rational-arc error for
polylogarithmically many modes and every bounded convolution test is smaller
than any prescribed multiple of the raw model's lower-bound scale. -/
theorem small_arc_model_margin (k : ℕ) (η : ℝ) (hη : 0<η) :
    ∀ᶠ X : ℕ in atTop, let M := X+2
      let z := FareyBrun.cut M 10
      let ℓ := Real.log (M:ℝ)
      ∀ L y : ℕ, z≤L → z≤y →
      ∀ (m : ℕ) [NeZero m] (S : Finset (ZMod m)) (d : ZMod m → ℕ) [∀ b, NeZero (d b)]
      (u : (b : ZMod m) → ZMod (d b) → ℂ) (θ : ZMod m → ℝ) (α β : ℝ),
      (S.card:ℝ)≤ℓ^k → |α|+|β|≤ℓ^k →
      (∀ b ∈ S, (d b:ℝ)≤ℓ^k ∧ |θ b| *X≤ℓ^k ∧ unitPairTest (u b)) →
      ∀ h : ZMod m → ℂ, (∀ j, ‖h j‖≤ℓ^k) → ∀ a : ZMod m,
        ‖PrimeFourier.band S (fun b => arcResidual (u b) α β z y L X (θ b)) h a‖ ≤ η*X/ℓ^4 := by
  let A := 5*k+6
  obtain ⟨C,hC,T,hT,ht⟩ := signed_arc_convolution A (by dsimp [A]; omega)
  have hM := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 2)
  filter_upwards [log_cutoff k T,(Real.tendsto_log_atTop.comp hM).eventually_ge_atTop (6*C*20^A/η),
    eventually_ge_atTop (2:ℕ)] with X hcut hlarge hX
  let M := X+2
  let z := FareyBrun.cut M 10
  let ℓ := Real.log (M:ℝ)
  obtain ⟨hz,hℓ,hlz,hsmall⟩ := hcut
  change T≤z at hz
  change 1≤ℓ at hℓ
  change ℓ≤20*Real.log (z:ℝ) at hlz
  change ℓ^k≤(z:ℝ)^(9/20:ℝ) at hsmall
  change 6*C*20^A/η ≤ ℓ at hlarge
  have hℓpos : 0<ℓ := by linarith
  have hlog : 0<Real.log (z:ℝ) := by linarith
  have hz1 : (1:ℝ)≤z := by exact_mod_cast (show 1≤z by omega)
  have h₁ : ℓ^k≤(z:ℝ) := hsmall.trans (by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num : (9/20:ℝ)≤1)))
  have hH : 1+(harmonic M:ℝ)≤3*ℓ := by have h := harmonic_le_one_add_log M; change _ ≤ 1+ℓ at h; linarith
  have hm : (M:ℝ)≤2*(X:ℝ) := by exact_mod_cast (show M≤2*X by dsimp [M]; omega)
  dsimp only
  intro L y hL hy m _ S d _ u θ α β hS hab hf h hh a
  have hd (b : ZMod m) (hb : b ∈ S) : d b ≤ min z ⌊(z:ℝ)^(9/20:ℝ)⌋₊ :=
    le_min (by exact_mod_cast (hf b hb).1.trans h₁) (Nat.le_floor ((hf b hb).1.trans hsmall))
  have he := ht z L X z y hz hL hy hy m S d u θ α β (ℓ^k) (one_le_pow₀ hℓ) hS hab
    (fun b hb => ⟨hd b hb,hf b hb⟩) h hh a
  refine he.trans ?_
  change C*(ℓ^k)^5*(M:ℝ)*(1+(harmonic M:ℝ))/(Real.log (z:ℝ))^A ≤ η*X/ℓ^4
  have hden : ℓ^A≤20^A*(Real.log (z:ℝ))^A := (pow_le_pow_left₀ hℓpos.le hlz A).trans_eq (mul_pow ..)
  have hrec : ((Real.log (z:ℝ))^A)⁻¹ ≤ (20:ℝ)^A/ℓ^A := by
    rw [←one_div,div_le_div_iff₀ (pow_pos hlog _) (pow_pos hℓpos _),one_mul]
    exact hden
  have hpow : ℓ^A = (ℓ^k)^5*ℓ^6 := by rw [show A=k*5+6 by dsimp [A]; omega,pow_add,pow_mul]
  have hnum := mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity : 0≤C*(ℓ^k)^5)) hH
    (by have := OAI.Problem337.DivisorSquareMean.real_harmonic_nonneg M; positivity) (by positivity)
  calc
    _ ≤ (C*(ℓ^k)^5*(2*(X:ℝ))*(3*ℓ))*((20:ℝ)^A/ℓ^A) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hnum hrec (by positivity) (by positivity)
    _ = (6*C*20^A/ℓ)*X/ℓ^4 := by rw [hpow]; field_simp [hℓpos.ne']; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg X)
      exact (div_le_iff₀ hℓpos).mpr (by linarith only [(div_le_iff₀ hη).mp hlarge])

private def crtClass (s d a b : ℕ) : ℕ :=
  if h : s.Coprime d then (Nat.chineseRemainder h a b).val else 0

private theorem crt_residues {s d a b : ℕ} (h : s.Coprime d) :
    Nat.ModEq s (crtClass s d a b) a ∧ Nat.ModEq d (crtClass s d a b) b := by
  rw [crtClass,dite_eq_left h]
  exact (Nat.chineseRemainder h a b).property

private theorem single_class {s d a b k : ℕ} (h : s.Coprime d) :
    Nat.ModEq s k a ∧ Nat.ModEq d k b ↔ Nat.ModEq (s*d) k (crtClass s d a b) := by
  obtain ⟨hs,hd⟩ := crt_residues (a:=a) (b:=b) h
  rw [←Nat.modEq_and_modEq_iff_modEq_mul h]
  exact and_congr ⟨fun hx => hx.trans hs.symm,fun hx => hx.trans hs⟩
    ⟨fun hx => hx.trans hd.symm,fun hx => hx.trans hd⟩

private theorem crt_unit {s d a b : ℕ} (h : s.Coprime d) (ha : a.Coprime s) (hb : b.Coprime d) :
    (crtClass s d a b).Coprime (s*d) := by
  obtain ⟨h₁,h₂⟩ := crt_residues (a:=a) (b:=b) h
  exact Nat.coprime_mul_iff_right.mpr ⟨h₁.gcd_eq.trans ha,h₂.gcd_eq.trans hb⟩

private def minusTwo (d : ℕ) : ℕ := (-(2:ZMod d)).val

private theorem neg_two_class {d : ℕ} (hd : 0<d) (k : ℕ) :
    d ∣ k+2 ↔ Nat.ModEq d k (minusTwo d) := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [←ZMod.natCast_eq_zero_iff,←ZMod.natCast_eq_natCast_iff,minusTwo,ZMod.natCast_zmod_val,
    Nat.cast_add,Nat.cast_ofNat,eq_neg_iff_add_eq_zero]

private theorem minus_two_unit {d : ℕ} (hd : 0<d) (ho : Nat.Coprime 2 d) :
    (minusTwo d).Coprime d := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [←ZMod.isUnit_iff_coprime,minusTwo,ZMod.natCast_zmod_val]
  exact ((ZMod.isUnit_iff_coprime 2 d).mpr ho).neg

private theorem dilute (s Q : ℕ) (hs : 0<s) (S : Finset ℕ) (r : ℕ → ℕ)
    (hc : ∀ d ∈ S, (r d).Coprime (s*d)) (hQ : ∀ d ∈ S, s*d ∈ Icc 1 Q)
    (F : ℕ → ℕ → ℝ) {K : ℝ}
    (hb : ∀ V : Finset ℕ, V ⊆ Icc 1 Q → ∀ a : ℕ → ℕ, (∀ d ∈ V,(a d).Coprime d) →
      ∑ d ∈ V, |F d (a d)| ≤ K) :
    ∑ d ∈ S, |F (s*d) (r d)| ≤ K := by
  let V := S.image (s*·)
  let a := fun q => r (q/s)
  have hv : V ⊆ Icc 1 Q := image_subset_iff.mpr hQ
  have hr (q : ℕ) (hq : q ∈ V) : (a q).Coprime q := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
    simpa only [a,Nat.mul_div_cancel_left _ hs] using hc d hd
  have he := hb V hv a hr
  dsimp only [V] at he
  rw [sum_image (fun x _ y _ hh => Nat.eq_of_mul_eq_mul_left hs hh)] at he
  simpa only [a,Nat.mul_div_cancel_left _ hs] using he

/-- Divisor sum before the finite sieve is removed. -/
def progressionWeight (S : Finset ℕ) (w : ℕ → ℝ) (v : ℕ) : ℝ :=
  ∑ d ∈ S, if d ∣ v then w d else 0

def divisorDensity (S : Finset ℕ) (w : ℕ → ℝ) : ℝ := ∑ d ∈ S, w d/d.totient

private theorem signed_sum (S : Finset ℕ) (w f g : ℕ → ℝ) (hw : ∀ d ∈ S, |w d|≤1) :
    |(∑ d ∈ S,w d*f d)-(∑ d ∈ S,w d*g d)| ≤ ∑ d ∈ S, |f d-g d| := by
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro d hd
  rw [←mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw d hd)

private theorem prime_weight_class (s a L X : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hs : ∀ d ∈ S, 0<d ∧ s.Coprime d) :
    ∑ k ∈ (Ioc L X).filter (fun k => Nat.ModEq s k a),
      (if k.Prime then progressionWeight S w (k+2) else 0) =
      ∑ d ∈ S, w d * primeClass L X (s*d) (crtClass s d a (minusTwo d)) := by
  let I := (Ioc L X).filter (fun k => Nat.ModEq s k a)
  have he (k : ℕ) : (if k.Prime then progressionWeight S w (k+2) else 0) =
      ∑ d ∈ S, if k.Prime ∧ d ∣ k+2 then w d else 0 := by
    by_cases h : k.Prime <;> simp [h,progressionWeight]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  have hset : I.filter (fun k => k.Prime ∧ d ∣ k+2) = (Ioc L X).filter
      (fun k => k.Prime ∧ Nat.ModEq (s*d) k (crtClass s d a (minusTwo d))) := by
    ext k
    simp only [I,mem_filter,neg_two_class (hs d hd).1,←single_class (hs d hd).2]
    tauto
  change (∑ k ∈ I, if k.Prime ∧ d ∣ k+2 then w d else 0) = _
  rw [←sum_filter,hset,sum_const,nsmul_eq_mul,mul_comm,primeClass]

/-- Removing a signed sieve on the shifted prime in a reduced target class.
Its modulus average retains the CRT factor and the inverse-totient density. -/
theorem sifted_prime_principal (σ : ℝ) (hσ₀ : 0≤σ) (hσ : σ<1/2) (A : ℕ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, 2≤T ∧ ∀ Y L X s a : ℕ, T≤Y → Y≤L → 0<s → a.Coprime s →
      ∀ (S : Finset ℕ) (w : ℕ → ℝ), (∀ d ∈ S, 0<d ∧ s.Coprime d ∧ Nat.Coprime 2 d ∧
        s*d ≤ ⌊(Y:ℝ)^σ⌋₊ ∧ |w d|≤1) →
      |(∑ k ∈ (Ioc L X).filter (fun k => Nat.ModEq s k a),
        (if k.Prime then progressionWeight S w (k+2) else 0)) -
        smoothPrime L X * divisorDensity S w/s.totient| ≤ C*X/(Real.log Y)^A := by
  obtain ⟨C,hC,T,hT,hp⟩ := prime_class_replacement_level σ hσ₀ hσ A hA
  refine ⟨C,hC,T,hT,?_⟩
  intro Y L X s a hY hl hs ha S w hS
  let r := fun d => crtClass s d a (minusTwo d)
  have hr (d : ℕ) (hd : d ∈ S) : (r d).Coprime (s*d) :=
    crt_unit (hS d hd).2.1 ha (minus_two_unit (hS d hd).1 (hS d hd).2.2.1)
  have hb := dilute s _ hs S r hr (fun d hd => mem_Icc.mpr
      ⟨Nat.mul_pos hs (hS d hd).1,(hS d hd).2.2.2.1⟩)
    (fun q b => primeClass L X q b - smoothPrime L X/q.totient) (hp Y L X hY hl)
  rw [prime_weight_class _ _ _ _ _ _ (fun d hd => ⟨(hS d hd).1,(hS d hd).2.1⟩)]
  have he : smoothPrime L X*divisorDensity S w/s.totient =
      ∑ d ∈ S, w d*(smoothPrime L X/(s*d).totient) := by
    unfold divisorDensity
    rw [mul_sum,sum_div]
    apply sum_congr rfl; intro d hd
    rw [Nat.totient_mul (hS d hd).2.1,Nat.cast_mul]; ring
  rw [he]
  exact (signed_sum S w _ _ (fun d hd => (hS d hd).2.2.2.2)).trans hb

private theorem shifted_divisibility {d k : ℕ} : d ∣ k ↔ Nat.ModEq d (k+2) 2 := by
  simpa only [Nat.zero_add] using
    ((Nat.modEq_zero_iff_dvd (n:=d) (a:=k)).symm.trans (Nat.ModEq.add_iff_right (Nat.ModEq.refl (n:=d) 2)).symm)

private theorem triple_weight_class (s a L X lo hi y : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hs : ∀ d ∈ S, s.Coprime d) :
    ∑ k ∈ (Ioc L X).filter (fun k => Nat.ModEq s k a),
      (if ChenSieve.triple lo hi y (k+2) then progressionWeight S w k else 0) =
      ∑ d ∈ S, w d*tripleClass (L+2) (X+2) lo hi y (s*d) (crtClass s d (a+2) 2) := by
  let I := (Ioc L X).filter (fun k => Nat.ModEq s k a)
  let P := ChenSieve.triple lo hi y
  have he (k : ℕ) : (if P (k+2) then progressionWeight S w k else 0) =
      ∑ d ∈ S, if P (k+2) ∧ d ∣ k then w d else 0 := by
    by_cases h : P (k+2) <;> simp [h,progressionWeight]
  change (∑ k ∈ I, if P (k+2) then progressionWeight S w k else 0) = _
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  have hcard : (I.filter (fun k => P (k+2) ∧ d ∣ k)).card =
      ((Ioc (L+2) (X+2)).filter (fun k => P k ∧ Nat.ModEq (s*d) k (crtClass s d (a+2) 2))).card := by
    apply card_bij (fun k _ => k+2)
    · intro k hk
      obtain ⟨h,ht,hdiv⟩ := mem_filter.mp hk
      obtain ⟨hI,ha⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_Ioc.mpr (by have := mem_Ioc.mp hI; omega),ht,
        (single_class (hs d hd)).mp ⟨ha.add_right 2,shifted_divisibility.mp hdiv⟩⟩
    · intro _ _ _ _ _; omega
    · intro n hn
      obtain ⟨hI,ht,hr⟩ := mem_filter.mp hn
      obtain ⟨hl,hx⟩ := mem_Ioc.mp hI
      have he : n-2+2=n := by omega
      obtain ⟨hr₁,hr₂⟩ := (single_class (hs d hd)).mpr hr
      rw [←he] at hr₁ hr₂ ht
      exact ⟨n-2,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr (by omega),
        Nat.ModEq.add_right_cancel (Nat.ModEq.refl 2) hr₁⟩,ht,shifted_divisibility.mpr hr₂⟩,he⟩
  rw [←sum_filter,sum_const,nsmul_eq_mul,hcard,mul_comm,tripleClass]

/-- Uniform removal of signed divisor weights from the switched progression
for moduli in the directly averaged range of the largest prime factor. -/
theorem sifted_triple_principal (A : ℕ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, 2≤T ∧ ∀ Y L X lo hi y s a : ℕ, T≤Y → Y≤y → 0<s → (a+2).Coprime s →
      ∀ (S : Finset ℕ) (w : ℕ → ℝ), (∀ d ∈ S, 0<d ∧ s.Coprime d ∧ Nat.Coprime 2 d ∧
        s*d ≤ min lo ⌊(Y:ℝ)^(9/20:ℝ)⌋₊ ∧ |w d|≤1) →
      |(∑ k ∈ (Ioc L X).filter (fun k => Nat.ModEq s k a),
        (if ChenSieve.triple lo hi y (k+2) then progressionWeight S w k else 0)) -
        smoothTriple (L+2) (X+2) lo hi y * divisorDensity S w/s.totient| ≤
        C*(X+2:ℕ)*(harmonic (X+2):ℝ)/(Real.log Y)^A := by
  obtain ⟨C,hC,T,hT,hp⟩ := triple_class_replacement A hA
  refine ⟨C,hC,T,hT,?_⟩
  intro Y L X lo hi y s a hY hy hs ha S w hS
  let r := fun d => crtClass s d (a+2) 2
  have hr (d : ℕ) (hd : d ∈ S) : (r d).Coprime (s*d) :=
    crt_unit (hS d hd).2.1 ha (hS d hd).2.2.1
  have hb := dilute s _ hs S r hr (fun d hd => mem_Icc.mpr
      ⟨Nat.mul_pos hs (hS d hd).1,(hS d hd).2.2.2.1⟩)
    (fun q b => tripleClass (L+2) (X+2) lo hi y q b - smoothTriple (L+2) (X+2) lo hi y/q.totient)
    (hp Y (L+2) (X+2) lo hi y hY hy)
  rw [triple_weight_class _ _ _ _ _ _ _ _ _ (fun d hd => (hS d hd).2.1)]
  have he : smoothTriple (L+2) (X+2) lo hi y*divisorDensity S w/s.totient =
      ∑ d ∈ S, w d*(smoothTriple (L+2) (X+2) lo hi y/(s*d).totient) := by
    unfold divisorDensity
    rw [mul_sum,sum_div]
    apply sum_congr rfl; intro d hd
    rw [Nat.totient_mul (hS d hd).2.1,Nat.cast_mul]; ring
  rw [he]
  exact (signed_sum S w _ _ (fun d hd => (hS d hd).2.2.2.2)).trans hb

open MathlibNt.SieveTheory.LinearSieve ChenSieve

private theorem primeRosserExpansion (n P : ℕ) (hP : 0<P) (w : ℕ → ℝ) :
    (∑ d ∈ (n.gcd P).divisors, w d) = progressionWeight P.divisors w n := by
  unfold progressionWeight
  rw [←sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  simp [Nat.mem_divisors,Nat.dvd_gcd_iff,(Nat.gcd_pos_of_pos_right n hP).ne',hP.ne',and_comm]

private def mediumRows (z y D : ℕ) : Finset (ℕ × ℕ) :=
  (((Ioc z y).filter Nat.Prime) ×ˢ (primorial z).divisors).filter (fun e => e.2<D/e.1)

private theorem medium_row_data {z y D : ℕ} {e : ℕ × ℕ} (he : e ∈ mediumRows z y D) :
    e.1.Prime ∧ z<e.1 ∧ e.2 ∣ primorial z ∧ e.1.Coprime e.2 ∧ 0<e.1*e.2 ∧ e.1*e.2≤D := by
  obtain ⟨hp,hD⟩ := mem_filter.mp he
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  obtain ⟨hi,hp'⟩ := mem_filter.mp h₁
  have hlo := (mem_Ioc.mp hi).1
  have hd := (Nat.mem_divisors.mp h₂).1
  refine ⟨hp',hlo,hd,hp'.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hlo) (hp'.dvd_primorial_iff.mp (h.trans hd))),
    Nat.mul_pos hp'.pos (Nat.pos_of_dvd_of_pos hd (primorial_pos _)),?_⟩
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le hp'.pos).mp hD.le

private theorem medium_product_inj (z y D : ℕ) :
    Set.InjOn (fun e : ℕ × ℕ => e.1*e.2) (mediumRows z y D) := by
  rintro ⟨p,d⟩ hpd ⟨q,e⟩ hqe he
  obtain ⟨hp,hz,_,_,_,_⟩ := medium_row_data hpd
  obtain ⟨hq,_,hed,_,_,_⟩ := medium_row_data hqe
  change p*d=q*e at he
  have hdiv : p∣q*e := he ▸ dvd_mul_right p d
  rcases hp.dvd_mul.mp hdiv with hq' | he'
  · have hpq : p=q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hq'
    subst q
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp.pos he)
  · exact ((not_le_of_gt hz) (hp.dvd_primorial_iff.mp (he'.trans hed))).elim

private theorem medium_row_sum (z y D n : ℕ) (hn : 0<n) :
    mediumRosserSum z y D n = ∑ e ∈ mediumRows z y D,
      if e.1*e.2∣n then upperRosserWeight (primorial z) (D/e.1) e.2 else 0 := by
  let S := (Ioc z y).filter Nat.Prime
  have hset : (medium y n).filter (fun p => z<p) = S.filter (fun p => p∣n) := by
    ext p
    have h₀ : n≠0 := hn.ne'
    simp only [medium,S,mem_filter,mem_Ioc,Nat.mem_primeFactors]
    tauto
  rw [mediumRosserSum,hset,sum_filter,mediumRows]
  conv_rhs => rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hI,hpr⟩ := mem_filter.mp hp
  have hzp := (mem_Ioc.mp hI).1
  rw [upperRosserSum,primeRosserExpansion _ _ (primorial_pos _),progressionWeight]
  have pull (f : ℕ → ℝ) : (if p∣n then ∑ d ∈ (primorial z).divisors,f d else 0) =
      ∑ d ∈ (primorial z).divisors, if p∣n then f d else 0 := by by_cases h : p∣n <;> simp [h]
  rw [pull]
  apply sum_congr rfl
  intro d hd
  have hcop : p.Coprime d := hpr.coprime_iff_not_dvd.mpr (fun h =>
    (not_le_of_gt hzp) (hpr.dvd_primorial_iff.mp (h.trans (Nat.mem_divisors.mp hd).1)))
  have iff' : p*d∣n ↔ p∣n ∧ d∣n :=
    ⟨fun h => ⟨(dvd_mul_right p d).trans h,(dvd_mul_left d p).trans h⟩,fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  change (if p∣n then (if d∣n then _ else 0) else 0) =
    (if d<D/p then (if p*d∣n then _ else 0) else 0)
  by_cases h : d<D/p
  · by_cases h₁ : p∣n <;> by_cases h₂ : d∣n <;> simp [iff',h,h₁,h₂]
  · simp [upperRosserWeight,h]

/-- On each medium modulus there is only one possible prime above z. This
keeps its coefficient bounded even after summing over all the medium primes. -/
theorem finite_rosser_coefficients (z y D : ℕ) :
    ∃ w : ℕ → ℝ, (∀ d, |w d|≤2) ∧ ∀ n : ℕ, 0<n →
      lowerRosserSum z D n-mediumRosserSum z y D n/2 =
        progressionWeight (Icc 1 D) w n := by
  let R := mediumRows z y D
  let π := fun e : ℕ × ℕ => e.1*e.2
  let S := R.image π
  let u := fun e : ℕ × ℕ => upperRosserWeight (primorial z) (D/e.1) e.2
  let v := fun d : ℕ => if h : ∃ e ∈ R, π e=d then u h.choose else 0
  have hv (e : ℕ × ℕ) (he : e ∈ R) : v (π e) = u e := by
    have hx : ∃ e' ∈ R, π e'=π e := ⟨e,he,rfl⟩
    rw [show v (π e) = u hx.choose from dite_eq_left hx]
    exact congrArg u (medium_product_inj z y D hx.choose_spec.1 he hx.choose_spec.2)
  have hsub : S ⊆ Icc 1 D := by
    rintro d hd
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    have h := medium_row_data he
    exact mem_Icc.mpr ⟨h.2.2.2.2.1,h.2.2.2.2.2⟩
  let l := lowerRosserWeight (primorial z) D
  refine ⟨fun d => l d-v d/2,?_,?_⟩
  · intro d
    have hlow := abs_lowerRosserWeight_le_one (primorial z) D d
    have hup : |v d|≤1 := by
      dsimp only [v]
      split
      · exact abs_upperRosserWeight_le_one ..
      · norm_num
    refine (abs_sub ..).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    dsimp only [l]; linarith
  intro n hn
  have hlo : lowerRosserSum z D n = progressionWeight (Icc 1 D) l n := by
    rw [lowerRosserSum,primeRosserExpansion _ _ (primorial_pos _)]
    unfold progressionWeight
    let J := (primorial z).divisors ∩ Icc 1 D
    let w := fun d => if d∣n then l d else 0
    change (∑ d ∈ (primorial z).divisors,w d) = ∑ d ∈ Icc 1 D,w d
    calc
      _ = ∑ d ∈ J,w d := (sum_subset (inter_subset_left (s₂:=Icc 1 D)) (by
        intro d hd hnot
        have hd₀ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (primorial_pos z)
        have hD : ¬d<D := fun h => hnot (mem_inter.mpr ⟨hd,mem_Icc.mpr ⟨hd₀,h.le⟩⟩)
        simp [w,l,lowerRosserWeight,hD])).symm
      _ = _ := sum_subset (inter_subset_right (s₁:=(primorial z).divisors)) (by
        intro d hd hnot
        have hp : d ∉ (primorial z).divisors := fun hx => hnot (mem_inter.mpr ⟨hx,hd⟩)
        have he : l d=0 := ite_eq_right (fun h => hp h.1)
        simp only [w,he,ite_self])
  have hmed : mediumRosserSum z y D n = progressionWeight (Icc 1 D) v n := by
    rw [medium_row_sum z y D n hn]
    unfold progressionWeight
    calc
      _ = ∑ d ∈ S, if d∣n then v d else 0 := by
        rw [sum_image (medium_product_inj z y D)]
        apply sum_congr rfl
        intro e he
        rw [hv e he]
      _ = _ := sum_subset hsub (by
        intro d _ hnot
        have h : ¬∃ e ∈ R, π e=d := by simpa only [S,mem_image] using hnot
        have he : v d=0 := dite_eq_right h
        rw [he]; simp)
  rw [hlo,hmed]
  unfold progressionWeight
  rw [sum_div,←sum_sub_distrib]
  apply sum_congr rfl; intro d _
  split_ifs <;> ring

def primeCoefficient (z y D : ℕ) : ℕ → ℝ := (finite_rosser_coefficients z y D).choose

def reducedDivisors (s D : ℕ) : Finset ℕ :=
  (Icc 1 D).filter (fun d => s.Coprime d ∧ Nat.Coprime 2 d)

private theorem reduce_divisors (s D n : ℕ) (w : ℕ → ℝ) (hs : s.Coprime n) (he : Nat.Coprime 2 n) :
    progressionWeight (Icc 1 D) w n = progressionWeight (reducedDivisors s D) w n := by
  unfold progressionWeight
  symm
  apply sum_subset (filter_subset _ _)
  intro d hd hnot
  have hn : ¬d∣n := fun h => hnot (mem_filter.mpr ⟨hd,hs.coprime_dvd_right h,he.coprime_dvd_right h⟩)
  rw [ite_eq_right hn]

def primePrincipal (z y D s : ℕ) : ℝ :=
  divisorDensity (reducedDivisors s D) (primeCoefficient z y D)

/-- The entire lower prime sieve, including every medium-prime upper sieve
at level D/p, has the stated principal term below any fixed sub-half level.
The two unit conditions concern opposite members of the shifted pair. -/
theorem rosser_prime_major_class (σ : ℝ) (hσ₀ : 0≤σ) (hσ : σ<1/2) (A : ℕ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, 2≤T ∧ ∀ Y L X z y D s a : ℕ, T≤Y → Y≤L →
      0<s → a.Coprime s → (a+2).Coprime s → s*D≤⌊(Y:ℝ)^σ⌋₊ →
      |(∑ k ∈ (Ioc L X).filter (fun k => Nat.ModEq s k a), if k.Prime then
        lowerRosserSum z D (k+2) - mediumRosserSum z y D (k+2)/2 else 0) -
        smoothPrime L X*primePrincipal z y D s/s.totient| ≤ C*X/(Real.log Y)^A := by
  obtain ⟨C,hC,T,hT,hp⟩ := sifted_prime_principal σ hσ₀ hσ A hA
  refine ⟨2*C,by positivity,T,hT,?_⟩
  intro Y L X z y D s a hY hl hs ha ha' hD
  let S := reducedDivisors s D
  let w := primeCoefficient z y D
  let w' := fun d => w d/2
  obtain ⟨hw,he⟩ := (finite_rosser_coefficients z y D).choose_spec
  have hS (d : ℕ) (hd : d ∈ S) : 0<d ∧ s.Coprime d ∧ Nat.Coprime 2 d ∧
      s*d≤⌊(Y:ℝ)^σ⌋₊ ∧ |w' d|≤1 := by
    obtain ⟨hI,hcop,hodd⟩ := mem_filter.mp hd
    obtain ⟨hd0,hmax⟩ := mem_Icc.mp hI
    refine ⟨hd0,hcop,hodd,(Nat.mul_le_mul_left s hmax).trans hD,?_⟩
    change |w d/2|≤1
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [show |w d|≤2 from hw d]
  let I := (Ioc L X).filter (fun k => Nat.ModEq s k a)
  have hscale (n : ℕ) : progressionWeight S w n = 2*progressionWeight S w' n := by
    unfold progressionWeight
    rw [mul_sum]
    apply sum_congr rfl; intro d _
    by_cases h : d∣n <;> simp [h,w']
    ring
  have hterm (k : ℕ) (hk : k ∈ I) :
      (if k.Prime then lowerRosserSum z D (k+2)-mediumRosserSum z y D (k+2)/2 else 0) =
      2*(if k.Prime then progressionWeight S w' (k+2) else 0) := by
    obtain ⟨hI,hres⟩ := mem_filter.mp hk
    by_cases hpr : k.Prime
    · simp only [ite_eq_left hpr]
      rw [he (k+2) (by omega)]
      have hpar : Nat.ModEq 2 (k+2) k := by simp [Nat.ModEq]
      have hk2 : k.Coprime 2 := hpr.coprime_iff_not_dvd.mpr (fun hd =>
        (not_le_of_gt (by have := (mem_Ioc.mp hI).1; omega : 2<k)) (Nat.le_of_dvd (by decide : 0<2) hd))
      have hkpair : (k+2).Coprime s := (hres.add_right 2).gcd_eq.trans ha'
      exact (reduce_divisors s D (k+2) w hkpair.symm (show (k+2).Coprime 2 from hpar.gcd_eq.trans hk2).symm).trans (hscale _)
    · simp [hpr]
  have hden : primePrincipal z y D s = 2*divisorDensity S w' := by
    change (∑ d ∈ S, w d/d.totient)=2*∑ d ∈ S,w' d/d.totient
    rw [mul_sum]; apply sum_congr rfl; intro d _; dsimp only [w']; ring
  rw [sum_congr rfl hterm,←mul_sum,hden,show smoothPrime L X*(2*divisorDensity S w')/s.totient =
    2*(smoothPrime L X*divisorDensity S w'/s.totient) by ring,←mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left (hp Y L X s a hY hl hs ha S w' hS) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)


open ConductorArcs

private def tripleSet (X lo hi y : ℕ) : Finset ℕ :=
  (Ioc 0 X).filter (ChenSieve.triple lo hi y)

private def characterMass {q : ℕ} (S : Finset ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ S, χ (n:ZMod q)

private theorem character_local_average {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    localFactor χ = if χ=1 then 1 else 0 := by
  by_cases h : χ=1
  · subst χ
    rw [localFactor,MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient]
    have hφ : (q.totient:ℂ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    simp [hφ]
  · simp [localFactor,h,MulChar.sum_eq_zero_of_ne_one h]

/-- Complete triple counts in the small conductor, including the principal
character. The same smooth mass is used at every level. -/
private theorem small_character (A : ℕ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, 2≤T ∧ ∀ Y X lo hi y : ℕ, T≤Y → Y≤y →
      ∀ (q : ℕ) [NeZero q], q ≤ min lo ⌊(Y:ℝ)^(9/20:ℝ)⌋₊ → ∀ χ : DirichletCharacter ℂ q,
      ‖characterMass (tripleSet X lo hi y) χ -
        (if χ=1 then (smoothTriple 0 X lo hi y:ℂ) else 0)‖ ≤
        (q:ℝ)*(C*X*(harmonic X:ℝ)/(Real.log Y)^A) := by
  obtain ⟨C,hC,T,hT,hp⟩ := triple_class_replacement A hA
  refine ⟨C,hC,T,hT,?_⟩
  intro Y X lo hi y hY hy q _ hq χ
  let S := tripleSet X lo hi y
  let H := smoothTriple 0 X lo hi y
  let B := C*X*(harmonic X:ℝ)/(Real.log Y)^A
  have hlog : 0<Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  have hB : 0≤B := by dsimp [B]; have := OAI.Problem337.DivisorSquareMean.real_harmonic_nonneg X; positivity
  have hc : characterMass S χ = ∑ a : ZMod q, χ a*(tripleClass 0 X lo hi y q a.val:ℂ) := by
    rw [characterMass,←sum_fiberwise_of_maps_to (s:=S) (t:=univ) (g:=fun k : ℕ => (k:ZMod q))
      (fun _ _ => mem_univ _) (fun k : ℕ => χ (k:ZMod q))]
    apply sum_congr rfl
    intro a _
    have hset : S.filter (fun k : ℕ => (k:ZMod q)=a) =
        (Ioc 0 X).filter (fun k => ChenSieve.triple lo hi y k ∧ Nat.ModEq q k a.val) := by
      ext k
      simp only [S,tripleSet,mem_filter,←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,and_assoc]
    rw [sum_eq_card_nsmul (b:=χ a) (fun k hk => congrArg χ (mem_filter.mp hk).2),hset,nsmul_eq_mul,mul_comm]
    simp [tripleClass]
  have hm : (if χ=1 then (H:ℂ) else 0)=(∑ a : ZMod q, χ a)*((H:ℂ)/q.totient) := by
    calc _ = localFactor χ*(H:ℂ) := by rw [character_local_average]; split_ifs <;> ring
         _ = _ := by unfold localFactor; ring
  change ‖characterMass S χ-(if χ=1 then (H:ℂ) else 0)‖≤(q:ℝ)*B
  rw [hc,hm,sum_mul,←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _a : ZMod q, B := by
      apply sum_le_sum
      intro a _
      by_cases hu : a.val.Coprime q
      · have h := hp Y 0 X lo hi y hY hy {q} (singleton_subset_iff.mpr (mem_Icc.mpr ⟨NeZero.pos q,hq⟩))
          (fun _ => a.val) (by intro d hd; obtain rfl := mem_singleton.mp hd; exact hu)
        rw [sum_singleton] at h
        rw [←mul_sub,norm_mul,←Complex.ofReal_natCast,←Complex.ofReal_div,←Complex.ofReal_sub,Complex.norm_real,
          Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (abs_nonneg _) (DirichletCharacter.norm_le_one ..)).trans h
      · have hnu : ¬IsUnit a := by
          intro ho; apply hu; apply (ZMod.isUnit_iff_coprime ..).mp; rwa [ZMod.natCast_zmod_val]
        rw [χ.map_nonunit hnu,zero_mul,zero_mul,sub_zero,norm_zero]; exact hB
    _ = _ := by simp

private theorem triple_rough_factor {n p lo hi y : ℕ} (hn : ChenSieve.triple lo hi y n)
    (hp : p.Prime) (hd : p∣n) : lo<p := by
  obtain ⟨a,b,c,ha,hb,hc,hlo,_,hab,_,hbc,rfl⟩ := hn
  rcases hp.dvd_mul.mp hd with hp'|hp'
  · rcases hp.dvd_mul.mp hp' with hp'|hp'
    · rwa [(Nat.prime_dvd_prime_iff_eq hp ha).mp hp']
    · rw [(Nat.prime_dvd_prime_iff_eq hp hb).mp hp']; exact hlo.trans_le hab
  · rw [(Nat.prime_dvd_prime_iff_eq hp hc).mp hp']; exact hlo.trans_le (hab.trans hbc)

private theorem factor_count {q : ℕ} (hq : 0<q) : q.primeFactors.card ≤ Nat.log 2 q := by
  apply Nat.le_log_of_pow_le (by decide)
  calc
    _ = ∏ _p ∈ q.primeFactors, (2:ℕ) := by simp
    _ ≤ ∏ p ∈ q.primeFactors, p := prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ _ := Nat.le_of_dvd hq q.prod_primeFactors_dvd

private theorem imprimitive_loss (X lo hi y q : ℕ) (hq : 0<q) (χ : DirichletCharacter ℂ q) :
    ‖characterMass (tripleSet X lo hi y) χ - characterMass (tripleSet X lo hi y) χ.primitiveCharacter‖ ≤
      (Nat.log 2 q:ℝ)*((X:ℝ)/(lo+1:ℕ)) := by
  let S := tripleSet X lo hi y
  let F := q.primeFactors.filter (fun p => lo<p)
  let U := fun p : ℕ => (Ioc 0 X).filter (fun n => p∣n)
  let B := S.filter (fun n => ¬n.Coprime q)
  have hsub : B ⊆ F.biUnion U := by
    intro n hn
    obtain ⟨hnS,hbad⟩ := mem_filter.mp hn
    obtain ⟨hI,ht⟩ := mem_filter.mp hnS
    obtain ⟨p,hp,hpn,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp.mem_primeFactors hpq hq.ne',triple_rough_factor ht hp hpn⟩,
      mem_filter.mpr ⟨hI,hpn⟩⟩
  have hcard : B.card≤F.card*(X/(lo+1)) := (card_le_card hsub).trans (card_biUnion_le_card_mul F U _ (by
    intro p hp
    dsimp only [U]
    rw [Nat.Ioc_filter_dvd_card_eq_div]
    exact Nat.div_le_div_left (mem_filter.mp hp).2 (Nat.succ_pos lo)))
  unfold characterMass
  rw [←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ n ∈ S, if ¬n.Coprime q then (1:ℝ) else 0 := by
      apply sum_le_sum; intro n _
      by_cases h : n.Coprime q
      · have he : χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q) := by
          simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime h.isCoprime
        simp [he,h]
      · rw [χ.map_nonunit (fun hh => h ((ZMod.isUnit_iff_coprime ..).mp hh)),zero_sub,norm_neg,ite_eq_left h]
        exact DirichletCharacter.norm_le_one ..
    _ = (B.card:ℝ) := sum_boole ..
    _ ≤ (F.card:ℝ)*(X/(lo+1):ℕ) := by exact_mod_cast hcard
    _ ≤ _ := mul_le_mul (by exact_mod_cast ((card_filter_le ..).trans (factor_count hq) : F.card≤Nat.log 2 q))
      Nat.cast_div_le (Nat.cast_nonneg _) (by positivity)

private theorem low_count (q R : ℕ) (hq : 0<q) :
    ((univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor≤R)).card ≤ R^2 := by
  let i : DirichletCharacter ℂ q → Sigma (DirichletCharacter ℂ) := fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
  let back : Sigma (DirichletCharacter ℂ) → DirichletCharacter ℂ q :=
    fun p => if h : p.1∣q then DirichletCharacter.changeLevel h p.2 else 1
  have hb (χ : DirichletCharacter ℂ q) : back (i χ)=χ := by
    dsimp only [back,i]; rw [dite_eq_left χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
  let V := (Icc 1 R).sigma (fun d => (univ : Finset (DirichletCharacter ℂ d)))
  have hi : Function.Injective i := fun a b e => by simpa only [hb] using congrArg back e
  have hm (χ : DirichletCharacter ℂ q) (hχ : χ ∈ univ.filter (fun v : DirichletCharacter ℂ q => v.conductor≤R)) :
      i χ ∈ V := by
    have : NeZero q := ⟨hq.ne'⟩
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero,(mem_filter.mp hχ).2⟩,mem_univ _⟩
  apply (card_le_card_of_injOn i hm hi.injOn).trans
  rw [card_sigma]
  calc
    _ ≤ ∑ _d ∈ Icc 1 R, R := by
      apply sum_le_sum; intro d hd
      let : NeZero d := ⟨Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hd).1⟩
      rw [card_univ,←Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ]
      exact (Nat.totient_le d).trans (mem_Icc.mp hd).2
    _ = _ := by simp [Nat.card_Icc,sq]



private def conductorBand (q R : ℕ) := (univ : Finset (DirichletCharacter ℂ q)).filter
  (fun χ => χ.conductor ∈ Ioc R (2*R))

private theorem high_character_band (Q R j X lo hi y : ℕ) (hR : 0<R) (Y : ℝ)
    (hY : 0<Y) (hr : Y≤R) (hQ : (R:ℝ)*Y≤Real.sqrt X) (hj : X+1≤2^j)
    (hcut : Y^2≤(lo+1:ℕ)) (hloX : lo+1≤X) :
    (∑ q ∈ Icc 1 Q, (∑ χ ∈ conductorBand q R, ‖characterMass (tripleSet X lo hi y) χ‖)/q.totient) ≤
      (Nat.log 2 X+1:ℕ)*(2*(harmonic Q:ℝ)^2*((j:ℝ)+1)*
        ((4+16*Real.sqrt (harmonic ((2*R)^2):ℝ)+8*(harmonic ((2*R)^2):ℝ))*(X:ℝ)/Y)) := by
  let I := range (Nat.log 2 X+1)
  let U := fun i => min (2^(i+1)-1) (X/(lo+1))
  let W := fun i => min (X/2^i) (X/(lo+1))
  let S := fun i => tripleValues X lo hi y (2^i) (U i) 1 (W i)
  let V := 2*(harmonic Q:ℝ)^2*((j:ℝ)+1)*((4+16*Real.sqrt (harmonic ((2*R)^2):ℝ)+8*(harmonic ((2*R)^2):ℝ))*(X:ℝ)/Y)
  have hm (q : ℕ) (χ : DirichletCharacter ℂ q) :
      ‖characterMass (tripleSet X lo hi y) χ‖ ≤ ∑ i ∈ I, ‖characterMass (S i) χ‖ := by
    have he : tripleSet X lo hi y = (Icc 1 X).filter (ChenSieve.triple lo hi y) := rfl
    rw [characterMass,he,triple_shell_sum]
    exact norm_sum_le ..
  have hb (i : ℕ) (hi' : i ∈ I) : ∑ q ∈ Icc 1 Q, (∑ χ ∈ conductorBand q R, ‖characterMass (S i) χ‖)/q.totient ≤ V := by
    obtain ⟨hU,hArea,hW,hHeight⟩ := ConductorArcs.shell_large_sieve_bounds hi' hj hcut hloX
    let ψ := (1 : DirichletCharacter ℂ 1)
    have hone (k : ℕ) : ψ (k:ZMod 1)=1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).mpr (Nat.coprime_one_right k))
    simpa only [V,S,characterMass,conductorBand,hone,one_mul] using (triple_major_high_saving Q R j X lo hi y (2^i) (U i) 1 (W i)
      hR hU Y hY hArea hW hHeight hr hQ ψ)
  change _ ≤ (Nat.log 2 X+1:ℕ)*V
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ i ∈ I, (∑ χ ∈ conductorBand q R, ‖characterMass (S i) χ‖)/q.totient := by
      apply sum_le_sum; intro q _
      rw [←sum_div,sum_comm (s:=I)]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact sum_le_sum (fun χ _ => hm q χ)
    _ = _ := sum_comm
    _ ≤ ∑ _i ∈ I,V := sum_le_sum hb
    _ = _ := by simp [I]

private def charError {q : ℕ} (S : Finset ℕ) (H : ℝ) (χ : DirichletCharacter ℂ q) : ℝ :=
  ‖characterMass S χ - (if χ=1 then (H:ℂ) else 0)‖

private theorem projection_error (S : Finset ℕ) (H : ℝ) {q r : ℕ} (hq : 0<q) (hr : r.Coprime q) :
    |(((S.filter (fun k => Nat.ModEq q k r)).card:ℕ):ℝ)-H/q.totient| ≤
      (∑ χ : DirichletCharacter ℂ q, charError S H χ)/q.totient := by
  let : NeZero q := ⟨hq.ne'⟩
  let z := (r:ZMod q)⁻¹
  have hu : IsUnit z := by
    let u := ZMod.unitOfCoprime r hr
    exact (u⁻¹).isUnit
  have hc : (((S.filter (fun k => Nat.ModEq q k r)).card:ℕ):ℂ) =
      (q.totient:ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ z*characterMass S χ := by
    rw [←sum_boole]
    simp_rw [characterMass,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    have he : Nat.ModEq q k r ↔ Nat.ModEq q r k := ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
    simp only [he]
    rw [←full_residue_projection hq r k hr,←mul_sum]
    rfl
  have he : (((S.filter (fun k => Nat.ModEq q k r)).card:ℕ):ℂ)-(H:ℂ)/q.totient =
      (q.totient:ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ z*(characterMass S χ-(if χ=1 then (H:ℂ) else 0)) := by
    simp only [mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,MulChar.one_apply hu,one_mul]
    rw [hc]; ring
  calc
    _ = ‖(((S.filter (fun k => Nat.ModEq q k r)).card:ℕ):ℂ)-(H:ℂ)/q.totient‖ := by
      rw [←Complex.ofReal_natCast (n:=q.totient),←Complex.ofReal_div,←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    _ = _ := congrArg norm he
    _ ≤ _ := by
      rw [norm_mul,norm_inv,Complex.norm_natCast,div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (norm_sum_le ..).trans (sum_le_sum (fun χ _ => by
        by_cases hχ : χ=1 <;> simp only [charError,hχ,ite_true,ite_false,norm_mul] <;>
          exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ z)))

private theorem band_partition_char {q R J : ℕ} (f : DirichletCharacter ℂ q → ℝ) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor ∈ Ioc R (R*2^J)), f χ) =
      ∑ i ∈ range J, ∑ χ ∈ conductorBand q (R*2^i),f χ := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ,←ih]
    simp only [conductorBand,sum_filter,←sum_add_distrib]
    apply sum_congr rfl; intro χ _
    have hmono : R≤R*2^J := Nat.le_mul_of_pos_right _ (by positivity)
    have he : R*2^(J+1)=2*(R*2^J) := by ring
    simp only [he,mem_Ioc]
    split_ifs <;> first | omega | ring


def tripleBandCost (Q R j X : ℕ) (Y : ℝ) : ℝ :=
  (Nat.log 2 X+1:ℕ)*(2*(harmonic Q:ℝ)^2*((j:ℝ)+1)*
    ((4+16*Real.sqrt (harmonic ((2*R)^2):ℝ)+8*(harmonic ((2*R)^2):ℝ))*(X:ℝ)/Y))

private theorem tripleBandCost_mono {Q j X r t : ℕ} {Y : ℝ} (hY : 0<Y) (hr : r≤t) :
    tripleBandCost Q r j X Y ≤ tripleBandCost Q t j X Y := by
  have hh : (harmonic ((2*r)^2):ℝ) ≤ (harmonic ((2*t)^2):ℝ) :=
    OAI.Problem337.DivisorSquareMean.real_harmonic_mono (by gcongr)
  unfold tripleBandCost
  gcongr

/-- A finite mean-value bound for the entire ordered three-prime sequence.
The maximum over reduced classes can be taken independently at each modulus.
All conductors occur, including the principal character at imprimitive levels. -/
theorem triple_all_moduli (A : ℕ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, 2≤T ∧ ∀ Y₀ X lo hi y Q R J j : ℕ, T≤Y₀ → Y₀≤y →
      0<R → R ≤ min lo ⌊(Y₀:ℝ)^(9/20:ℝ)⌋₊ → Q≤R*2^J → ∀ Y : ℝ, 0<Y → Y≤R →
      (R*2^J:ℕ)*Y≤Real.sqrt X → X+1≤2^j → Y^2≤(lo+1:ℕ) → lo+1≤X →
      ∀ V : Finset ℕ, V ⊆ Icc 1 Q → ∀ r : ℕ → ℕ, (∀ q ∈ V,(r q).Coprime q) →
      ∑ q ∈ V, |tripleClass 0 X lo hi y q (r q)-smoothTriple 0 X lo hi y/q.totient| ≤
        (R:ℝ)^2*(harmonic Q:ℝ)^2*((R:ℝ)*(C*X*(harmonic X:ℝ)/(Real.log Y₀)^A)+
          (Nat.log 2 Q:ℝ)*((X:ℝ)/(lo+1:ℕ))) + (J:ℝ)*tripleBandCost Q (R*2^J) j X Y := by
  obtain ⟨C,hC,T,hT,hs⟩ := small_character A hA
  refine ⟨C,hC,T,hT,?_⟩
  intro Y₀ X lo hi y Q R J j hT₀ h₀ hR hsmall hQ Y hY hr hmax hj hcut hlo V hV r hcop
  let S := tripleSet X lo hi y
  let H := smoothTriple 0 X lo hi y
  let K := C*X*(harmonic X:ℝ)/(Real.log Y₀)^A
  let L := (R:ℝ)*K+(Nat.log 2 Q:ℝ)*((X:ℝ)/(lo+1:ℕ))
  let I := Icc 1 Q
  let low := fun q => (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor≤R)
  let f := fun (q : ℕ) (χ : DirichletCharacter ℂ q) => charError S H χ
  have hlog : 0<Real.log (Y₀:ℝ) := Real.log_pos (by exact_mod_cast (show 1<Y₀ by omega))
  have hK : 0≤K := by dsimp [K]; have := OAI.Problem337.DivisorSquareMean.real_harmonic_nonneg X; positivity
  have hL : 0≤L := by dsimp only [L]; positivity
  have hn (q : ℕ) (χ : DirichletCharacter ℂ q) : 0≤f q χ := norm_nonneg _
  have hlow (q : ℕ) (hq : q∈I) (χ : DirichletCharacter ℂ q) (hχ : χ ∈ low q) : f q χ ≤ L := by
    obtain ⟨hq₀,hqQ⟩ := mem_Icc.mp hq
    let : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq₀⟩
    let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hc := (mem_filter.mp hχ).2
    have h₁ := hs Y₀ X lo hi y hT₀ h₀ χ.conductor (hc.trans hsmall) χ.primitiveCharacter
    simp only [primitiveCharacter_eq_one_iff hq₀ χ] at h₁
    let P : ℂ := if χ=1 then (H:ℂ) else 0
    have he : f q χ = ‖characterMass S χ-P‖ := by
      by_cases h : χ=1 <;> simp only [f,charError,P,h,ite_true,ite_false]
    rw [he]
    calc
      _ ≤ ‖characterMass S χ-characterMass S χ.primitiveCharacter‖+
          ‖characterMass S χ.primitiveCharacter-P‖ := by
        simpa only [dist_eq_norm] using dist_triangle (characterMass S χ) (characterMass S χ.primitiveCharacter) P
      _ ≤ (Nat.log 2 q:ℝ)*((X:ℝ)/(lo+1:ℕ))+(χ.conductor:ℝ)*K := by
        apply add_le_add (imprimitive_loss X lo hi y q hq₀ χ)
        exact h₁
      _ ≤ L := by
        dsimp only [L]; rw [add_comm]; gcongr
  have lowSum : ∑ q ∈ I, (∑ χ ∈ low q, f q χ)/q.totient ≤ (R:ℝ)^2*(harmonic Q:ℝ)^2*L := by
    calc
      _ ≤ ∑ q ∈ I, (1/(q.totient:ℝ))*((R:ℝ)^2*L) := by
        apply sum_le_sum; intro q hq
        rw [one_div,←div_eq_inv_mul]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        calc
          _ ≤ ∑ _χ ∈ low q,L := sum_le_sum (hlow q hq)
          _ = ((low q).card:ℝ)*L := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast low_count q R (mem_Icc.mp hq).1) hL
      _ ≤ _ := by
        rw [←sum_mul]
        exact (mul_le_mul_of_nonneg_right (sum_totient_reciprocal_le Q) (by positivity)).trans_eq (by ring)
  have hband (q i : ℕ) (hq : q∈I) (χ : DirichletCharacter ℂ q) (hχ : χ ∈ conductorBand q (R*2^i)) :
      f q χ = ‖characterMass S χ‖ := by
    let : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hq).1⟩
    have hlow' := (mem_Ioc.mp (mem_filter.mp hχ).2).1
    have hRi : 0<R*2^i := by positivity
    have hne : χ≠1 := by
      rintro rfl; rw [DirichletCharacter.conductor_one] at hlow'; omega
    simp [f,charError,hne]
  have splitq (q : ℕ) (hq : q∈I) : (∑ χ, f q χ) =
      (∑ χ ∈ low q,f q χ) + ∑ i ∈ range J, ∑ χ ∈ conductorBand q (R*2^i), ‖characterMass S χ‖ := by
    have hc (χ : DirichletCharacter ℂ q) : χ.conductor≤R*2^J :=
      (Nat.le_of_dvd (mem_Icc.mp hq).1 χ.conductor_dvd_level).trans ((mem_Icc.mp hq).2.trans hQ)
    have he : (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => ¬χ.conductor≤R) =
        univ.filter (fun χ => χ.conductor ∈ Ioc R (R*2^J)) := by
      ext χ; simp [hc χ]
    rw [←sum_filter_add_sum_filter_not univ (fun χ : DirichletCharacter ℂ q => χ.conductor≤R) (f q),he,
      band_partition_char]
    congr 1
    apply sum_congr rfl; intro i _
    exact sum_congr rfl (hband q i hq)
  have highSum (i : ℕ) (hi' : i∈range J) :
      ∑ q ∈ I,(∑ χ ∈ conductorBand q (R*2^i), ‖characterMass S χ‖)/q.totient ≤
        tripleBandCost Q (R*2^J) j X Y := by
    have hir : R≤R*2^i := Nat.le_mul_of_pos_right _ (by positivity)
    have hit : R*2^i≤R*2^J := by gcongr; exact (mem_range.mp hi').le
    have hx : ((R*2^i:ℕ):ℝ)*Y≤Real.sqrt X :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hit) hY.le).trans hmax
    exact (high_character_band Q (R*2^i) j X lo hi y (hR.trans_le hir) Y hY
      (hr.trans (by exact_mod_cast hir)) hx hj hcut hlo).trans (tripleBandCost_mono hY hit)
  calc
    _ ≤ ∑ q ∈ V,(∑ χ,f q χ)/q.totient := by
      apply sum_le_sum; intro q hq
      have he : S.filter (fun k => Nat.ModEq q k (r q)) =
          (Ioc 0 X).filter (fun n => ChenSieve.triple lo hi y n ∧ Nat.ModEq q n (r q)) := by
        ext n; simp only [S,tripleSet,mem_filter,and_assoc]
      simpa only [he,tripleClass] using projection_error S H (mem_Icc.mp (hV hq)).1 (hcop q hq)
    _ ≤ ∑ q ∈ I,(∑ χ,f q χ)/q.totient :=
      sum_le_sum_of_subset_of_nonneg hV (fun q _ _ => div_nonneg (sum_nonneg (fun χ _ => hn q χ)) (Nat.cast_nonneg _))
    _ = (∑ q ∈ I, (∑ χ ∈ low q,f q χ)/q.totient) +
        ∑ i ∈ range J, ∑ q ∈ I, (∑ χ ∈ conductorBand q (R*2^i), ‖characterMass S χ‖)/q.totient := by
      rw [sum_comm (s:=range J),←sum_add_distrib]
      apply sum_congr rfl; intro q hq
      simp only [splitq q hq,add_div,sum_div]
    _ ≤ _ := (add_le_add lowSum (sum_le_sum highSum)).trans_eq (by simp only [sum_const,card_range,nsmul_eq_mul]; rfl)

private theorem interval_difference (f : ℕ → ℝ) {a l u : ℕ} (hl : l≤u) :
    (∑ n ∈ Ioc a u,f n)-(∑ n ∈ Ioc a l,f n)=∑ n ∈ Ioc (max l a) u,f n := by
  have he : Ioc a u = Ioc a l ∪ Ioc (max l a) u := by
    ext k; simp only [mem_Ioc,mem_union,max_lt_iff]; omega
  have hd : Disjoint (Ioc a l) (Ioc (max l a) u) := by
    apply disjoint_left.mpr
    intro k h₁ h₂; exact (not_lt_of_ge (mem_Ioc.mp h₁).2) ((le_max_left ..).trans_lt (mem_Ioc.mp h₂).1)
  rw [he,sum_union hd]; ring

private theorem triple_class_window {L X : ℕ} (hL : L≤X) (lo hi y q r : ℕ) :
    tripleClass L X lo hi y q r = tripleClass 0 X lo hi y q r - tripleClass 0 L lo hi y q r := by
  simpa only [tripleClass,←sum_boole,max_eq_left (Nat.zero_le L)] using
    (interval_difference (fun n => if ChenSieve.triple lo hi y n ∧ Nat.ModEq q n r then 1 else 0) (a:=0) hL).symm

private theorem triple_smooth_window {L X : ℕ} (hL : L≤X) (lo hi y : ℕ) :
    smoothTriple L X lo hi y = smoothTriple 0 X lo hi y - smoothTriple 0 L lo hi y := by
  let F := fun m => smoothPrime (lastLower 0 m) (L/m)
  have hsub : pairSet L lo hi y ⊆ pairSet X lo hi y :=
    filter_subset_filter _ (Icc_subset_Icc_right hL)
  have he : ∑ m ∈ pairSet L lo hi y,F m = ∑ m ∈ pairSet X lo hi y,F m := by
    apply sum_subset hsub
    intro m hm hn
    have hlt : L < m := by
      by_contra! hh
      exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hm).1).1,hh⟩,(mem_filter.mp hm).2⟩)
    simp [F,smoothPrime,Nat.div_eq_of_lt hlt]
  unfold smoothTriple
  change _ = _ - ∑ m ∈ pairSet L lo hi y,F m
  rw [he,←sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  have h := interval_difference invLog (a:=SwitchedArcs.largerFactor m-1) (show L/m ≤ X/m from Nat.div_le_div_right hL)
  simpa only [F,smoothPrime,lastLower,Nat.zero_div,Nat.zero_max] using h.symm

def tripleMeanCost (C : ℝ) (A Y₀ X lo Q R J j : ℕ) (Y : ℝ) : ℝ :=
  (R:ℝ)^2*(harmonic Q:ℝ)^2*((R:ℝ)*(C*X*(harmonic X:ℝ)/(Real.log Y₀)^A)+
    (Nat.log 2 Q:ℝ)*((X:ℝ)/(lo+1:ℕ))) + (J:ℝ)*tripleBandCost Q (R*2^J) j X Y

private theorem interval_mean_of_prefix {L X lo hi y Q : ℕ} (hl : L≤X) {B₁ B₂ : ℝ}
    (hX : ∀ V : Finset ℕ, V ⊆ Icc 1 Q → ∀ r : ℕ → ℕ, (∀ q ∈ V,(r q).Coprime q) →
      ∑ q ∈ V, |tripleClass 0 X lo hi y q (r q)-smoothTriple 0 X lo hi y/q.totient| ≤ B₁)
    (hL : ∀ V : Finset ℕ, V ⊆ Icc 1 Q → ∀ r : ℕ → ℕ, (∀ q ∈ V,(r q).Coprime q) →
      ∑ q ∈ V, |tripleClass 0 L lo hi y q (r q)-smoothTriple 0 L lo hi y/q.totient| ≤ B₂) :
    ∀ V : Finset ℕ, V ⊆ Icc 1 Q → ∀ r : ℕ → ℕ, (∀ q ∈ V,(r q).Coprime q) →
      ∑ q ∈ V, |tripleClass L X lo hi y q (r q)-smoothTriple L X lo hi y/q.totient| ≤ B₁+B₂ := by
  intro V hV r hr
  have he (q : ℕ) := triple_class_window hl lo hi y q (r q)
  simp_rw [he,triple_smooth_window hl lo hi y,sub_div]
  calc
    _ ≤ ∑ q ∈ V, (|tripleClass 0 X lo hi y q (r q)-smoothTriple 0 X lo hi y/q.totient|+
        |tripleClass 0 L lo hi y q (r q)-smoothTriple 0 L lo hi y/q.totient|) := by
      apply sum_le_sum; intro q _
      rw [show ∀ a b c d : ℝ, a-b-(c-d)=(a-c)-(b-d) by intros; ring]
      exact abs_sub ..
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add (hX V hV r hr) (hL V hV r hr)

def upperDivisors (W D s : ℕ) : Finset ℕ :=
  (primorial W).divisors.filter (fun d => d<D ∧ s.Coprime d ∧ Nat.Coprime 2 d)

def upperPrincipal (W D s : ℕ) : ℝ :=
  divisorDensity (upperDivisors W D s) (upperRosserWeight (primorial W) D)

private theorem reduce_upper_rosser {W D s k : ℕ} (hs : s.Coprime k) (ho : Nat.Coprime 2 k) :
    upperRosserSum W D k = progressionWeight (upperDivisors W D s) (upperRosserWeight (primorial W) D) k := by
  rw [upperRosserSum,primeRosserExpansion _ _ (primorial_pos W)]
  unfold progressionWeight
  symm
  apply sum_subset (filter_subset _ _)
  intro d hd hnot
  by_cases hdk : d∣k
  · have hcut : ¬ d<D := fun h => hnot (mem_filter.mpr ⟨hd,h,hs.coprime_dvd_right hdk,ho.coprime_dvd_right hdk⟩)
    simp [hdk,upperRosserWeight,hcut]
  · simp [hdk]

private theorem switched_class_from_mean {L X lo hi y W D s a Q : ℕ} {B : ℝ} (hlo : 2≤lo)
    (hs : 0<s) (ha : a.Coprime s) (ha' : (a+2).Coprime s) (hD : s*D≤Q)
    (hb : ∀ V : Finset ℕ, V ⊆ Icc 1 Q → ∀ r : ℕ → ℕ, (∀ q ∈ V,(r q).Coprime q) →
      ∑ q ∈ V, |tripleClass (L+2) (X+2) lo hi y q (r q)-smoothTriple (L+2) (X+2) lo hi y/q.totient| ≤ B) :
    |(∑ k ∈ (Ioc L X).filter (fun k => Nat.ModEq s k a),
      if ChenSieve.triple lo hi y (k+2) then upperRosserSum W D k else 0) -
      smoothTriple (L+2) (X+2) lo hi y*upperPrincipal W D s/s.totient| ≤ B := by
  let S := upperDivisors W D s
  let w := upperRosserWeight (primorial W) D
  let r := fun d => crtClass s d (a+2) 2
  have hS {d : ℕ} (hd : d∈S) : 0<d ∧ s.Coprime d ∧ Nat.Coprime 2 d ∧ d<D := by
    obtain ⟨hdv,hcut,hc,ho⟩ := mem_filter.mp hd
    exact ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdv).1 (primorial_pos W),hc,ho,hcut⟩
  have hrow (d : ℕ) (hd : d∈S) : (r d).Coprime (s*d) := crt_unit (hS hd).2.1 ha' (hS hd).2.2.1
  have hmean := dilute s Q hs S r hrow (fun d hd => mem_Icc.mpr
    ⟨Nat.mul_pos hs (hS hd).1,(Nat.mul_le_mul_left s (hS hd).2.2.2.le).trans hD⟩)
    (fun q b => tripleClass (L+2) (X+2) lo hi y q b-smoothTriple (L+2) (X+2) lo hi y/q.totient) hb
  have he (k : ℕ) (hk : k ∈ (Ioc L X).filter (fun k => Nat.ModEq s k a)) :
      (if ChenSieve.triple lo hi y (k+2) then upperRosserSum W D k else 0) =
      (if ChenSieve.triple lo hi y (k+2) then progressionWeight S w k else 0) := by
    by_cases ht : ChenSieve.triple lo hi y (k+2)
    · simp only [ite_eq_left ht]
      have hk' : k.Coprime s := (mem_filter.mp hk).2.gcd_eq.trans ha
      have hpar : Nat.ModEq 2 (k+2) k := by simp [Nat.ModEq]
      have hc : Nat.Coprime 2 (k+2) := Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd =>
        (not_lt_of_ge hlo) (triple_rough_factor ht Nat.prime_two hd))
      exact reduce_upper_rosser hk'.symm (show k.Coprime 2 from hpar.gcd_eq.symm.trans hc.symm).symm
    · simp [ht]
  rw [sum_congr rfl he,triple_weight_class _ _ _ _ _ _ _ _ _ (fun d hd => (hS hd).2.1)]
  have hden : smoothTriple (L+2) (X+2) lo hi y*upperPrincipal W D s/s.totient =
      ∑ d ∈ S, w d*(smoothTriple (L+2) (X+2) lo hi y/(s*d).totient) := by
    unfold upperPrincipal divisorDensity
    rw [mul_sum,sum_div]
    apply sum_congr rfl; intro d hd
    rw [Nat.totient_mul (hS hd).2.1,Nat.cast_mul]; ring
  rw [hden]
  exact (signed_sum S w _ _ (fun d _ => abs_upperRosserWeight_le_one ..)).trans hmean

private theorem logs_below_power (b : ℕ) {c γ : ℝ} (hc : 0<c) (hγ : 0<γ) :
    ∀ᶠ X : ℕ in atTop, c*(Real.log (X:ℝ))^b ≤ (X:ℝ)^γ := by
  have h := (isLittleO_log_rpow_rpow_atTop (b:ℝ) hγ).bound (inv_pos.mpr hc)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h,eventually_ge_atTop (1:ℕ)] with X hX hx
  have hx' : (1:ℝ)≤X := by exact_mod_cast hx
  change ‖(Real.log (X:ℝ))^(b:ℝ)‖≤c⁻¹*‖(X:ℝ)^γ‖ at hX
  rw [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx') _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hX
  exact (mul_le_mul_of_nonneg_left hX hc.le).trans_eq (by field_simp)

private theorem log_two_count {X : ℕ} (hℓ : 1≤Real.log (X:ℝ)) :
    (Nat.log 2 X:ℝ)≤2*Real.log (X:ℝ) := by
  have h := Real.natLog_le_logb X 2
  rw [Real.logb] at h
  refine h.trans ((div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr ?_)
  nlinarith only [mul_nonneg (by linarith only [hℓ] : 0≤Real.log (X:ℝ))
    (by linarith only [Real.log_two_gt_d9] : 0≤2*Real.log 2-1)]

private theorem cost_below_half {C κ : ℝ} (hC : 0<C) (hκ : 0<κ) (A b a : ℕ)
    (hb : b=A+6) (ha : a=3*b+3+A) {X lo Q R J j : ℕ}
    (t : ℝ) (ht : 1≤t) (hR : (R:ℝ)≤2*t^b) (hQ : (harmonic Q:ℝ)≤2*t)
    (hX : (harmonic X:ℝ)≤2*t) (hL : κ*t≤Real.log (lo:ℝ))
    (hl : t^(2*b+3+A)≤(lo+1:ℕ)) (hlog : (Nat.log 2 Q:ℝ)≤2*t)
    (hxlog : ((Nat.log 2 X+1:ℕ):ℝ)≤3*t) (hj : (j:ℝ)+1≤4*t) (hJ : (J:ℝ)≤3*t)
    (hH : (harmonic ((2*(R*2^J))^2):ℝ)≤6*t) :
    tripleMeanCost C a lo X lo Q R J j (t^b) ≤
      (64*C/κ^a+32+50000)*X/t^A := by
  have ht' : 0<t := lt_of_lt_of_le zero_lt_one ht
  have hL' : 0<Real.log (lo:ℝ) := (mul_pos hκ ht').trans_le hL
  have ha' : (κ*t)^a ≤ (Real.log (lo:ℝ))^a := pow_le_pow_left₀ (by positivity) hL _
  have h1 : ((R:ℝ)^2*(harmonic Q:ℝ)^2)*((R:ℝ)*(C*X*(harmonic X:ℝ)/(Real.log (lo:ℝ))^a)) ≤
      (64*C/κ^a)*X/t^A := by
    have hx' := OAI.Problem337.DivisorSquareMean.real_harmonic_nonneg X
    have hq' := OAI.Problem337.DivisorSquareMean.real_harmonic_nonneg Q
    calc
      _ ≤ (2*t^b)^2*(2*t)^2*((2*t^b)*(C*X*(2*t)/(κ*t)^a)) := by gcongr
      _ = _ := by
        rw [mul_pow,ha]
        simp only [pow_add,pow_mul,show 3*b=b*3 by omega]
        field_simp
        ring
  have h2 : ((R:ℝ)^2*(harmonic Q:ℝ)^2)*((Nat.log 2 Q:ℝ)*((X:ℝ)/(lo+1:ℕ))) ≤ 32*X/t^A := by
    have hq' := OAI.Problem337.DivisorSquareMean.real_harmonic_nonneg Q
    calc
      _ ≤ (2*t^b)^2*(2*t)^2*((2*t)*((X:ℝ)/t^(2*b+3+A))) := by gcongr
      _ = _ := by
        simp only [pow_add,show 2*b=b*2 by omega,pow_mul]
        field_simp
        ring
  let H := (harmonic ((2*(R*2^J))^2):ℝ)
  have hH' : 0≤H := OAI.Problem337.DivisorSquareMean.real_harmonic_nonneg _
  have hs : Real.sqrt H ≤ 7*t := by
    calc _ ≤ 1+H := by nlinarith only [Real.sq_sqrt hH',sq_nonneg (Real.sqrt H-1),hH']
         _ ≤ _ := by change H≤6*t at hH; linarith
  have hbr : 4+16*Real.sqrt H+8*H≤164*t := by change H≤6*t at hH; linarith
  have h3 : (J:ℝ)*tripleBandCost Q (R*2^J) j X (t^b) ≤ 50000*X/t^A := by
    have hq' := OAI.Problem337.DivisorSquareMean.real_harmonic_nonneg Q
    unfold tripleBandCost
    calc
      _ ≤ (3*t)*((3*t)*(2*(2*t)^2*(4*t)*((164*t)*(X:ℝ)/t^b))) := by gcongr
      _ = 47232*X/t^A := by rw [hb,pow_add]; field_simp; ring
      _ ≤ _ := by gcongr; norm_num
  unfold tripleMeanCost
  rw [mul_add]
  exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)

/-- The switched prime products satisfy an averaged progression estimate at
every fixed level below one half, uniformly in both factor cutoffs. -/
theorem triple_subhalf_replacement (σ κ : ℝ) (hσ₀ : 0≤σ) (hσ : σ<1/2) (hκ : 0<κ) (A : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ lo hi y : ℕ, (X:ℝ)^κ≤lo → lo+1≤X → lo≤y →
      ∀ V : Finset ℕ, V ⊆ Icc 1 ⌊(X:ℝ)^σ⌋₊ → ∀ r : ℕ → ℕ, (∀ q ∈ V,(r q).Coprime q) →
      ∑ q ∈ V, |tripleClass 0 X lo hi y q (r q)-smoothTriple 0 X lo hi y/q.totient| ≤
        C*X/(Real.log X)^A := by
  let b := A+6
  let a := 3*b+3+A
  have ha : 0<a := by dsimp [a]; omega
  obtain ⟨C,hC,T,_,hpre⟩ := triple_all_moduli a ha
  refine ⟨64*C/κ^a+32+50000,by positivity,?_⟩
  let up := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [((tendsto_rpow_atTop hκ).comp up).eventually_ge_atTop (T:ℝ),
    (Real.tendsto_log_atTop.comp up).eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ),
    logs_below_power b (by norm_num : (0:ℝ)<2) (mul_pos hκ (by norm_num : (0:ℝ)<9/20)),
    logs_below_power (2*b+3+A) (by norm_num : (0:ℝ)<1) hκ,
    logs_below_power (2*b) (by norm_num : (0:ℝ)<4) (sub_pos.mpr hσ)] with X ht hh hx hsm hlow hsave
  intro lo hi y hlo hloX hly V hV r hr
  let t := Real.log (X:ℝ)
  let Y := t^b
  let R := ⌈Y⌉₊
  let Q := ⌊(X:ℝ)^σ⌋₊
  let j := Nat.log 2 X+1
  let J := Nat.log 2 Q+1
  have hX₁ : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have hX₀ : (0:ℝ)<X := zero_lt_one.trans_le hX₁
  change 1≤t at hh
  change (T:ℝ)≤(X:ℝ)^κ at ht
  change 2*t^b≤(X:ℝ)^(κ*(9/20:ℝ)) at hsm
  change 1*t^(2*b+3+A)≤(X:ℝ)^κ at hlow
  change 4*t^(2*b)≤(X:ℝ)^(1/2-σ) at hsave
  rw [one_mul] at hlow
  have hY : 1≤Y := one_le_pow₀ hh
  have hRlow : Y≤(R:ℝ) := Nat.le_ceil Y
  have hR : 0<R := by exact_mod_cast (zero_lt_one.trans_le (hY.trans hRlow))
  have hRhi : (R:ℝ)≤2*Y := by have := (Nat.ceil_lt_add_one (show 0≤Y by linarith)).le; change (⌈Y⌉₊:ℝ)≤2*Y; linarith
  have hRₛ : (R:ℝ) ≤ (lo:ℝ)^(9/20:ℝ) := (hRhi.trans hsm).trans (by
    rw [Real.rpow_mul hX₀.le]; exact Real.rpow_le_rpow (by positivity) hlo (by norm_num))
  have hRₗ : R≤lo := by
    exact_mod_cast (hRhi.trans (hsm.trans ((Real.rpow_le_rpow_of_exponent_le hX₁ (by linarith : κ*(9/20:ℝ)≤κ)).trans hlo)))
  have hQₗ : 1≤Q := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hX₁ hσ₀)
  have hQx : (Q:ℝ)≤(X:ℝ)^σ := Nat.floor_le (by positivity)
  have hQX : Q≤X := by exact_mod_cast hQx.trans ((Real.rpow_le_rpow_of_exponent_le hX₁ (by linarith : σ≤1)).trans_eq (Real.rpow_one _))
  have hpQ := Nat.lt_pow_succ_log_self (by decide : 1<2) Q
  have hjX := Nat.lt_pow_succ_log_self (by decide : 1<2) X
  have hJQ : Q≤R*2^J := hpQ.le.trans (Nat.le_mul_of_pos_left _ hR)
  have hJ' : (2^J:ℕ)≤2*Q := by
    dsimp [J]; rw [pow_succ,mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hmax : ((R*2^J:ℕ):ℝ)*Y ≤ Real.sqrt X := by
    calc
      _ ≤ (2*Y)*(2*(X:ℝ)^σ)*Y := by
        rw [Nat.cast_mul]; gcongr
        exact (by exact_mod_cast hJ' : ((2^J:ℕ):ℝ)≤2*Q).trans (by gcongr)
      _ = (4*t^(2*b))*(X:ℝ)^σ := by dsimp only [Y]; rw [show 2*b=b*2 by omega,pow_mul]; ring
      _ ≤ (X:ℝ)^(1/2-σ)*(X:ℝ)^σ := mul_le_mul_of_nonneg_right hsave (by positivity)
      _ = _ := by rw [←Real.rpow_add hX₀,sub_add_cancel,Real.sqrt_eq_rpow]
  have hcut : Y^2≤(lo+1:ℕ) := by
    calc
      _ = t^(2*b) := by dsimp only [Y]; rw [show 2*b=b*2 by omega,pow_mul]
      _ ≤ t^(2*b+3+A) := pow_le_pow_right₀ hh (by omega)
      _ ≤ _ := (hlow.trans hlo).trans (by exact_mod_cast Nat.le_succ lo)
  have htlo : T≤lo := by exact_mod_cast ht.trans hlo
  have hp := hpre lo X lo hi y Q R J j htlo hly hR (le_min hRₗ (Nat.le_floor hRₛ)) hJQ
    Y (zero_lt_one.trans_le hY) hRlow hmax hjX hcut hloX V hV r hr
  have hHX : (harmonic X:ℝ)≤2*t := harmonic_le_twice_log le_rfl hh
  have hHQ : (harmonic Q:ℝ)≤2*t := harmonic_le_twice_log hQX hh
  have hℓ : κ*t≤Real.log (lo:ℝ) := by
    have he := Real.log_le_log (Real.rpow_pos_of_pos hX₀ κ) hlo
    rwa [Real.log_rpow hX₀] at he
  have hlog := log_two_count hh
  have hqlog : (Nat.log 2 Q:ℝ)≤2*t :=
    (by exact_mod_cast Nat.log_mono_right (b:=2) hQX : (Nat.log 2 Q:ℝ)≤Nat.log 2 X).trans hlog
  have hJs : (J:ℝ)≤3*t := by dsimp only [J]; push_cast; linarith
  have hjs : (j:ℝ)+1≤4*t := by dsimp only [j]; push_cast; linarith
  have hnn : ((Nat.log 2 X+1:ℕ):ℝ)≤3*t := by push_cast; linarith
  have hxU : ((R*2^J:ℕ):ℝ)≤Real.sqrt X := (le_mul_of_one_le_right (Nat.cast_nonneg _) hY).trans hmax
  have hidx : (2*(R*2^J))^2≤4*X := by
    have hh' := pow_le_pow_left₀ (Nat.cast_nonneg _) hxU 2
    rw [Real.sq_sqrt hX₀.le] at hh'
    have := mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ)≤4)
    exact_mod_cast (by nlinarith only [this] : (2*((R*2^J:ℕ):ℝ))^2≤4*(X:ℝ))
  have hlog₄ : Real.log ((4*X:ℕ):ℝ)≤2*t+t := by
    push_cast
    rw [Real.log_mul (by norm_num) hX₀.ne',show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    change (2:ℝ)*Real.log 2+t≤2*t+t
    linarith only [Real.log_two_lt_d9,hh]
  have h₄ : 1≤Real.log ((4*X:ℕ):ℝ) := hh.trans (Real.log_le_log hX₀ (by exact_mod_cast (show X≤4*X by omega)))
  have hH := (harmonic_le_twice_log hidx h₄).trans (by linarith only [hlog₄] : 2*Real.log ((4*X:ℕ):ℝ)≤6*t)
  exact hp.trans (cost_below_half hC hκ A b a rfl rfl t hh hRhi hHQ hHX hℓ
    ((hlow.trans hlo).trans (by exact_mod_cast Nat.le_succ lo)) hqlog hnn hjs hJs hH)

/-- Uniform principal term for the full signed Chen sieve on a reduced class.
Every divisor weight is included up to the fixed sub-half joint level. Both
three-prime ranges are counted with their exact window and coefficient. -/
theorem rosser_chen_major_class (σ κ : ℝ) (hσ₀ : 0≤σ) (hσ : σ<1/2) (hκ : 0<κ) (A : ℕ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, 2≤T ∧ ∀ N L X z y W D s a : ℕ,
      T≤L → N/2≤L → L≤X → X≤N → 2≤z → z≤y → y+1≤L+2 → ((X+2:ℕ):ℝ)^κ≤z →
      0<s → a.Coprime s → (a+2).Coprime s → s*D≤⌊(L:ℝ)^σ⌋₊ →
      |(∑ k ∈ (Ioc L X).filter (fun k => Nat.ModEq s k a), rosserChenWeight N z y W D k) -
        archMass (primePrincipal z y D s) (upperPrincipal W D s) z y L X/s.totient| ≤
        C*(X+2:ℕ)/(Real.log L)^A := by
  obtain ⟨C₁,h₁,T₁,ht₁,hp⟩ := rosser_prime_major_class σ hσ₀ hσ A hA
  obtain ⟨C₂,h₂,hpre⟩ := triple_subhalf_replacement σ κ hσ₀ hσ hκ A
  obtain ⟨T₂,ht⟩ := eventually_atTop.mp hpre
  refine ⟨C₁+3*C₂,by positivity,max T₁ T₂,ht₁.trans (le_max_left ..),?_⟩
  intro N L X z y W D s a hL hNL hLX hXN hz hzy hyL hxz hs ha ha' hD
  let I := (Ioc L X).filter (fun k => Nat.ModEq s k a)
  let F := fun k : ℕ => if k.Prime then lowerRosserSum z D (k+2)-mediumRosserSum z y D (k+2)/2 else 0
  let G := fun lo hi (k : ℕ) => if triple lo hi y (k+2) then upperRosserSum W D k else 0
  have he (k : ℕ) (hk : k∈I) : rosserChenWeight N z y W D k = F k - (G z y k/2+G y (X+2) k) := by
    obtain ⟨hl,hx⟩ := mem_Ioc.mp (mem_filter.mp hk).1
    have hwin : N/2<k ∧ k≤N := ⟨hNL.trans_lt hl,hx.trans hXN⟩
    have hbound := triple_upper (lo:=y) (y:=y) (Nat.add_le_add_right hx 2)
    simp only [rosserChenWeight,ite_eq_left hwin,F,G,tripleLoss,hbound]
    split_ifs <;> ring
  let p₀ := smoothPrime L X*primePrincipal z y D s/s.totient
  let g₀ := fun lo hi => smoothTriple (L+2) (X+2) lo hi y*upperPrincipal W D s/s.totient
  have hp' : |(∑ k ∈ I,F k)-p₀| ≤ C₁*X/(Real.log L)^A :=
    hp L L X z y D s a ((le_max_left ..).trans hL) le_rfl hs ha ha' hD
  let K := C₂*(X+2:ℕ)/(Real.log L)^A
  have hlog : 0<Real.log (L:ℝ) := Real.log_pos (by exact_mod_cast (show 1<L by omega))
  have hg (lo hi : ℕ) (hlz : z≤lo) (hly : lo≤y) : |(∑ k ∈ I,G lo hi k)-g₀ lo hi| ≤ K+K := by
    have hb (u : ℕ) (hₗ : L+2≤u) (hᵤ : u≤X+2) (V : Finset ℕ) (hV : V ⊆ Icc 1 (s*D))
        (r : ℕ → ℕ) (hr : ∀ q ∈ V, (r q).Coprime q) :
        ∑ q ∈ V, |tripleClass 0 u lo hi y q (r q)-smoothTriple 0 u lo hi y/q.totient| ≤ K := by
      have hxlo : (u:ℝ)^κ≤lo := (Real.rpow_le_rpow (Nat.cast_nonneg u) (by exact_mod_cast hᵤ) hκ.le).trans
        (hxz.trans (by exact_mod_cast hlz))
      have hlU : L≤u := by omega
      have hσ' : (L:ℝ)^σ≤(u:ℝ)^σ := Real.rpow_le_rpow (Nat.cast_nonneg L) (by exact_mod_cast hlU) hσ₀
      have hq := hV.trans (Icc_subset_Icc_right (hD.trans (Nat.floor_mono hσ')))
      refine (ht u (by omega) lo hi y hxlo (by omega) hly V hq r hr).trans ?_
      have hm : Real.log (L:ℝ)≤Real.log (u:ℝ) := Real.log_le_log (by exact_mod_cast (show 0<L by omega) : (0:ℝ)<L) (by exact_mod_cast hlU)
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast hᵤ) h₂.le)
        (pow_pos hlog _) (pow_le_pow_left₀ hlog.le hm A)
    exact switched_class_from_mean (hz.trans hlz) hs ha ha' le_rfl (interval_mean_of_prefix
      (Nat.add_le_add_right hLX 2) (hb (X+2) (by omega) le_rfl) (hb (L+2) le_rfl (by omega)))
  have hm : archMass (primePrincipal z y D s) (upperPrincipal W D s) z y L X/s.totient =
      p₀ - (g₀ z y/2+g₀ y (X+2)) := by dsimp only [archMass,p₀,g₀]; ring
  rw [sum_congr rfl he,sum_sub_distrib,sum_add_distrib,←sum_div,hm]
  change |((∑ k ∈ I,F k) - ((∑ k ∈ I,G z y k)/2+∑ k ∈ I,G y (X+2) k))-
    (p₀-(g₀ z y/2+g₀ y (X+2)))| ≤ _
  have hab (a b c A' B' C' : ℝ) :
      |(a-(b/2+c))-(A'-(B'/2+C'))| ≤ |a-A'|+|b-B'|/2+|c-C'| := by
    rw [show (a-(b/2+c))-(A'-(B'/2+C'))=((a-A')-(b-B')/2)-(c-C') by ring]
    have h := abs_sub (a-A') ((b-B')/2)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    exact (abs_sub ..).trans (add_le_add h le_rfl)
  refine ((hab ..).trans (add_le_add (add_le_add hp' (div_le_div_of_nonneg_right
    (hg z y le_rfl hzy) (by norm_num))) (hg y (X+2) hzy le_rfl))).trans ?_
  have hn := mul_le_mul_of_nonneg_left (show (X:ℝ)≤(X+2:ℕ) by exact_mod_cast (show X≤X+2 by omega)) h₁.le
  dsimp only [K]
  linarith only [div_le_div_of_nonneg_right hn (pow_nonneg hlog.le A),
    show (C₁+3*C₂)*(X+2:ℕ)/(Real.log L)^A=C₁*(X+2:ℕ)/(Real.log L)^A+3*(C₂*(X+2:ℕ)/(Real.log L)^A) by ring]

/-- On a polylogarithmic family of reduced rational arcs, the error of the
actual signed sieve is below the raw model's convolution scale at every
target. The test function is arbitrary subject to its height bound. -/
theorem rosser_major_convolution (σ κ : ℝ) (hσ₀ : 0≤σ) (hσ : σ<1/2) (hκ : 0<κ)
    (k : ℕ) (η : ℝ) (hη : 0<η) :
    ∃ T : ℕ, ∀ N L X z y W D : ℕ, T≤L → N/2≤L → L≤X → X≤N → 2≤z → z≤y →
      y+1≤L+2 → ((X+2:ℕ):ℝ)^κ≤z → let ℓ := Real.log (L:ℝ)
      ∀ (m : ℕ) [NeZero m] (S : Finset (ZMod m)) (d : ZMod m → ℕ) [∀ b, NeZero (d b)]
      (u : (b : ZMod m) → ZMod (d b) → ℂ) (θ : ZMod m → ℝ),
      (S.card:ℝ)≤ℓ^k → (∀ b ∈ S, d b*D≤⌊(L:ℝ)^σ⌋₊ ∧ (d b:ℝ)≤ℓ^k ∧ |θ b| *X≤ℓ^k ∧ unitPairTest (u b)) →
      ∀ h : ZMod m → ℂ, (∀ v, ‖h v‖≤ℓ^k) → ∀ v : ZMod m,
        ‖PrimeFourier.band S (fun b => weightedArcResidual (u b) (rosserChenWeight N z y W D)
          (primePrincipal z y D (d b)) (upperPrincipal W D (d b)) z y L X (θ b)) h v‖ ≤ η*X/ℓ^4 := by
  let A := k*4+5
  obtain ⟨C,hC,T₀,hT₀,hc⟩ := rosser_chen_major_class σ κ hσ₀ hσ hκ A (by dsimp [A]; omega)
  let P := 1+2*Real.pi
  have hP : 0<P := by dsimp [P]; positivity
  obtain ⟨T₁,hT₁⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (max 1 (2*P*C/η)))
  refine ⟨max T₀ T₁,?_⟩
  intro N L X z y W D hL hNL hLX hXN hz hzy hyL hcut
  dsimp only
  intro m _ S d _ u θ hS hb h hh v
  let ℓ := Real.log (L:ℝ)
  let H := ℓ^k
  let B := C*(X+2:ℕ)/ℓ^A
  have ht := hT₁ L ((le_max_right ..).trans hL)
  have hℓ : 1≤ℓ := (le_max_left ..).trans ht
  have hℓp : 0<ℓ := zero_lt_one.trans_le hℓ
  have hH : 1≤H := one_le_pow₀ hℓ
  have hB : 0≤B := by dsimp [B]; positivity
  have hbnd (b : ZMod m) (hmem : b∈S) :
      ‖weightedArcResidual (u b) (rosserChenWeight N z y W D) (primePrincipal z y D (d b))
        (upperPrincipal W D (d b)) z y L X (θ b)‖ ≤ (P*H)*H*B := by
    obtain ⟨hd,hsize,hθ,hu⟩ := hb b hmem
    have hp := weighted_arc_from_classes (u b) hu (rosserChenWeight N z y W D) (primePrincipal z y D (d b))
      (upperPrincipal W D (d b)) z y L X (θ b) B hB (by
        intro t hlt ht a ha ha'
        have htcut := (Real.rpow_le_rpow (Nat.cast_nonneg (t+2))
          (show ((t+2:ℕ):ℝ)≤(X+2:ℕ) by exact_mod_cast Nat.add_le_add_right ht 2) hκ.le).trans hcut
        have he := hc N L t z y W D (d b) a.val ((le_max_left ..).trans hL) hNL hlt.le (ht.trans hXN)
          hz hzy hyL htcut (NeZero.pos _) ha ha' hd
        exact he.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by exact_mod_cast Nat.add_le_add_right ht 2) hC.le) (pow_nonneg hℓp.le A)))
    have hphase : 1+2*Real.pi*|θ b| *X≤P*H := by
      change |θ b| *X≤H at hθ
      dsimp only [P]; nlinarith only [mul_le_mul_of_nonneg_left hθ (by positivity : 0≤2*Real.pi),hH]
    exact hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul hphase hsize (Nat.cast_nonneg _) (by positivity)) hB)
  refine (band_pointwise S _ h v hbnd hh).trans ?_
  change (S.card:ℝ)*((P*H)*H*B)*H≤η*X/ℓ^4
  have h2 : ((X+2:ℕ):ℝ)≤2*X := by exact_mod_cast (show X+2≤2*X by omega)
  have hsmall : (2*P*C)/ℓ≤η := (div_le_iff₀ hℓp).mpr (by
    have hmax := (div_le_iff₀ hη).mp ((le_max_right 1 _).trans ht)
    change 2*P*C≤ℓ*η at hmax
    linarith only [hmax])
  have he : ℓ^A = (ℓ^k)^4*ℓ^5 := by simp only [A,pow_add,pow_mul]
  calc
    _ ≤ H*((P*H)*H*(C*(2*X)/ℓ^A))*H := by
      dsimp only [B]; gcongr
    _ = ((2*P*C)/ℓ)*((X:ℝ)/ℓ^4) := by dsimp only [H]; rw [he]; field_simp
    _ ≤ η*((X:ℝ)/ℓ^4) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := by ring

/-- For the cubic target and the original cutoff exponents, the reduced-arc
error of the complete finite sieve uses at most one quarter of the positive
two-form model convolution. The sieve level may approach any fixed exponent
below one half. -/
theorem rosser_major_model_quarter (τ ρ : ℝ) (hτ : 0≤τ) (hhalf : τ<1/2) (hρ : 0<ρ) (k : ℕ) :
    ∃ U₀ : ℕ, 0<U₀ ∧ ∀ U : ℕ, U₀≤U → ∀ᶠ N : ℕ in atTop,
      let M := N+2
      let L := N/2
      let z := FareyBrun.cut M 10
      let y := ⌊(M:ℝ)^(8/25:ℝ)⌋₊
      let W := FareyBrun.cut M 6
      let D := ⌊(L:ℝ)^τ⌋₊
      let ℓ := Real.log (M:ℝ)
      let model := fun v => (ρ/ℓ^2)*RoughModel.modelWeight N (FareyBrun.cut N U) v
      ∀ (m : ℕ) [NeZero m] (S : Finset (ZMod m)) (d : ZMod m → ℕ) [∀ b, NeZero (d b)]
        (u : (b : ZMod m) → ZMod (d b) → ℂ) (θ : ZMod m → ℝ),
      (S.card:ℝ)≤ℓ^k → (∀ b ∈ S,(d b:ℝ)≤ℓ^k ∧ |θ b| *N≤ℓ^k ∧ unitPairTest (u b)) →
      ∀ h : ZMod m → ℂ, (∀ v, ‖h v‖≤ℓ^k) → ∀ v : ZMod m,
      ∀ n : ℕ, 5*N≤4*n → 4*n≤7*N → Nat.mod n 6=4 → Compatible n →
        4*‖PrimeFourier.band S (fun b => weightedArcResidual (u b) (rosserChenWeight N z y W D)
          (primePrincipal z y D (d b)) (upperPrincipal W D (d b)) z y L N (θ b)) h v‖ ≤
          convolution (restrictCubes 7 model) (restrictCubes 13 model) n := by
  let σ := (τ+1/2)/2
  have hσ : σ<1/2 := by dsimp [σ]; linarith
  have hτσ : τ<σ := by dsimp [σ]; linarith
  obtain ⟨U₀,hU₀,c,hc,hmodel⟩ := ChenSieve.raw_model_square_margin ρ hρ k
  obtain ⟨T,ht⟩ := rosser_major_convolution σ (1/20) (hτ.trans hτσ.le) hσ (by norm_num)
    (k+1) (c/16) (by positivity)
  refine ⟨U₀,hU₀,?_⟩
  intro U hU
  have hup : Tendsto (fun n : ℕ => n/2) atTop atTop := tendsto_atTop.mpr (fun b =>
    (eventually_ge_atTop (2*b)).mono (fun n hn => by omega))
  have hℓ := (Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hup)).eventually_ge_atTop (2^k)
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 2))
  filter_upwards [hmodel U hU,hup.eventually (eventually_ge_atTop (max T 4)), hℓ,
    hup.eventually (logs_below_power (k+1) (by norm_num : (0:ℝ)<1) (sub_pos.mpr hτσ)),
    hpow.eventually_ge_atTop 2] with N hmod hL hlog hg hpow
  let M := N+2
  let L := N/2
  let l := Real.log (L:ℝ)
  let ℓ := Real.log (M:ℝ)
  let z := FareyBrun.cut M 10
  let y := ⌊(M:ℝ)^(8/25:ℝ)⌋₊
  let W := FareyBrun.cut M 6
  let D := ⌊(L:ℝ)^τ⌋₊
  change max T 4≤L at hL
  change 2^k≤l at hlog
  change 1*l^(k+1)≤(L:ℝ)^(σ-τ) at hg
  change 2≤(M:ℝ)^(1/20:ℝ) at hpow
  rw [one_mul] at hg
  have hLN : L≤N := Nat.div_le_self ..
  have hm : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by dsimp [M]; omega)
  have hm' := zero_lt_one.trans_le hm
  have hL' : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
  have hl : 1≤l := (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=k)).trans hlog
  have hℓp : 0<ℓ := Real.log_pos (by exact_mod_cast (show 1<M by dsimp [M]; omega))
  have hML : (M:ℝ)≤(L:ℝ)^2 := by
    have h₁ : M≤2*L+3 := by dsimp [M,L]; omega
    have h₂ := Nat.mul_le_mul_right L (show 4≤L by omega)
    exact_mod_cast (show M≤L^2 by rw [sq]; omega)
  have hlcomp : ℓ≤2*l := (Real.log_le_log hm' hML).trans_eq (by rw [Real.log_pow]; rfl)
  have hheight : ℓ^k≤l^(k+1) := calc
    _ ≤ (2*l)^k := pow_le_pow_left₀ hℓp.le hlcomp k
    _ ≤ _ := by rw [mul_pow,pow_succ,mul_comm]; exact mul_le_mul_of_nonneg_left hlog (by positivity)
  have hcut : (M:ℝ)^(1/20:ℝ)≤z := by
    have he : (M:ℝ)^(1/10:ℝ)=((M:ℝ)^(1/20:ℝ))^2 := by rw [←Real.rpow_mul_natCast hm'.le]; norm_num
    have hf := Nat.lt_floor_add_one ((M:ℝ)^(1/10:ℝ))
    change (M:ℝ)^(1/20:ℝ)≤(⌊(M:ℝ)^(1/10:ℝ)⌋₊:ℝ)
    nlinarith only [hpow,hf,he,sq_nonneg ((M:ℝ)^(1/20:ℝ)-2)]
  have hz : 2≤z := by exact_mod_cast hpow.trans hcut
  have hzy : z≤y := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hm (by norm_num : (1/10:ℝ)≤8/25))
  have hyL : y≤L := by
    have hsq : Real.sqrt (M:ℝ)≤L := (Real.sqrt_le_left hL'.le).mpr hML
    have hy' : (y:ℝ)≤(M:ℝ)^(8/25:ℝ) := Nat.floor_le (by positivity)
    rw [Real.sqrt_eq_rpow] at hsq
    exact_mod_cast hy'.trans ((Real.rpow_le_rpow_of_exponent_le hm (by norm_num : (8/25:ℝ)≤1/2)).trans hsq)
  dsimp only
  intro m _ S d _ u θ hS hb h hh v n hn₁ hn₂ hn₆ hnloc
  have hd (b : ZMod m) (hmemb : b∈S) : d b*D≤⌊(L:ℝ)^σ⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    have hd' := (hb b hmemb).1.trans (hheight.trans hg)
    have hD : (D:ℝ)≤(L:ℝ)^τ := Nat.floor_le (by positivity)
    exact (mul_le_mul hd' hD (Nat.cast_nonneg D) (by positivity)).trans_eq (by rw [←Real.rpow_add hL',sub_add_cancel])
  have hband := ht N L N z y W D ((le_max_left ..).trans hL) le_rfl hLN le_rfl hz hzy (by omega) hcut
    m S d u θ (hS.trans hheight) (fun b hmemb => ⟨hd b hmemb,(hb b hmemb).1.trans hheight,
      (hb b hmemb).2.1.trans hheight,(hb b hmemb).2.2⟩) h (fun v => (hh v).trans hheight) v
  have hmarg : c/16*N/l^4 ≤ c*N/ℓ^4 := by
    have hp := pow_le_pow_left₀ hℓp.le hlcomp 4
    apply (div_le_div_iff₀ (pow_pos (zero_lt_one.trans_le hl) _) (pow_pos hℓp _)).mpr
    have he := mul_le_mul_of_nonneg_left hp (by positivity : 0≤c/16*N)
    nlinarith only [he]
  exact (mul_le_mul_of_nonneg_left (hband.trans hmarg) (by norm_num : (0:ℝ)≤4)).trans
    (hmod n hn₁ hn₂ hn₆ hnloc).1

open ArithmeticFunction DirichletCharacter

private theorem mangoldt_trig_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℝ} (hs : 1<s) :
    0 ≤ 3*(-logDeriv riemannZeta (s:ℂ)).re - 4*(logDeriv χ.LFunction (s:ℂ)).re -
      (logDeriv (χ^2).LFunction (s:ℂ)).re := by
  have hsc : 1<(s:ℂ).re := hs
  let a := fun n : ℕ => vonMangoldt n/(n:ℝ)^s
  have hz : HasSum a (-logDeriv riemannZeta (s:ℂ)).re := by
    have h := Complex.hasSum_re (LSeriesSummable_vonMangoldt hsc).hasSum
    change HasSum _ (LSeries (fun n : ℕ => (vonMangoldt n:ℂ)) (s:ℂ)).re at h
    rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hsc,neg_div] at h
    refine h.congr_fun (fun n => ?_)
    rcases eq_or_ne n 0 with rfl|hn
    · simp [a]
    · rw [LSeries.term_of_ne_zero hn]
      symm
      change ((vonMangoldt n:ℂ)/(((n:ℝ):ℂ)^(s:ℂ))).re = _
      rw [←Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp [a,Complex.div_ofReal_re]
  have hc (ψ : DirichletCharacter ℂ q) : HasSum (fun n : ℕ => a n*(ψ (n:ZMod q)).re)
      (-logDeriv ψ.LFunction (s:ℂ)).re := by
    have h := Complex.hasSum_re (LSeriesSummable_twist_vonMangoldt ψ hsc).hasSum
    change HasSum _ (LSeries ((fun n : ℕ => ψ (n:ZMod q))*(fun n : ℕ => (vonMangoldt n:ℂ))) (s:ℂ)).re at h
    rw [LSeries_twist_vonMangoldt_eq ψ hsc,←deriv_LFunction_eq_deriv_LSeries ψ hsc,←LFunction_eq_LSeries ψ hsc,neg_div] at h
    refine h.congr_fun (fun n => ?_)
    rcases eq_or_ne n 0 with rfl|hn
    · simp [a]
    · rw [LSeries.term_of_ne_zero hn]
      symm
      change ((ψ (n:ZMod q)*(vonMangoldt n:ℂ))/(((n:ℝ):ℂ)^(s:ℂ))).re = _
      rw [←Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp [a,Complex.div_ofReal_re]; ring
  have hsum := ((hz.mul_left 3).add ((hc χ).mul_left 4)).add (hc (χ^2))
  have hterm (n : ℕ) : 0≤3*a n+4*(a n*(χ (n:ZMod q)).re)+a n*((χ^2) (n:ZMod q)).re := by
    let v := χ (n:ZMod q)
    have hv : v.re^2+v.im^2≤1 := by
      have h : ‖v‖^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg v) (χ.norm_le_one (n:ZMod q)) 2
      rw [Complex.sq_norm] at h
      simpa only [Complex.normSq_apply,pow_two,one_mul] using h
    have ht : 0≤3+4*v.re+(v*v).re := by
      rw [Complex.mul_re]
      nlinarith only [hv,sq_nonneg (v.re+1)]
    have h₀ : 0≤a n := div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [MulChar.pow_apply' χ (by decide : (2:ℕ)≠0),pow_two]
    change 0≤3*a n+4*(a n*v.re)+a n*(v*v).re
    nlinarith only [mul_nonneg h₀ ht]
  have h := hsum.summable.sum_le_tsum ∅ (fun n _ => hterm n)
  rw [sum_empty,hsum.tsum_eq] at h
  simp only [Complex.neg_re] at h ⊢
  linarith

/-- The logarithmic real zero-free interval at a common level also holds
for nonquadratic characters. Positivity of 3+4 cos(t)+cos(2t) separates
their real zeros from the pole of the zeta function. -/
theorem no_real_exceptional_zero :
    ∃ κ : ℝ, 0<κ ∧ κ<1 ∧ ∀ P : ℝ, 3≤P → ∀ (q : ℕ) [NeZero q], (q:ℝ)≤P →
      ∀ (χ : DirichletCharacter ℂ q) (β : ℝ), 1-κ/Real.log P≤β → β<1 → χ.LFunction (β:ℂ)≠0 := by
  obtain ⟨κ₀,hκ₀,hκ₁,hquad⟩ := no_quadratic_exceptional_zero
  obtain ⟨C,hC,hζ⟩ := OAI.SiegelZeros.WeightedTorusJets.exists_upper_bound_zeta_logDeriv_re
  let M : ℝ := 130200*2501
  let A := 5*M+3*C+8
  let η := (8*(A+1))⁻¹
  have hM : 0<M := by norm_num [M]
  have hA : 0<A := by dsimp only [A]; positivity
  have hη : 0<η := by dsimp only [η]; positivity
  have hη₁ : η≤1 := by apply (inv_le_one₀ (by positivity : 0<8*(A+1))).mpr; linarith
  let κ := min κ₀ (η/10)
  have hκ : 0<κ := lt_min hκ₀ (by positivity)
  refine ⟨κ,hκ,(min_le_left ..).trans_lt hκ₁,?_⟩
  intro P hP q _ hq χ β hβ hβ₁
  have hlogP : 0<Real.log P := Real.log_pos (by linarith)
  by_cases h₂ : χ^2=1
  · apply hquad P hP q hq χ h₂ β _ hβ₁
    exact (sub_le_sub_left (div_le_div_of_nonneg_right (min_le_left ..) hlogP.le) 1).trans hβ
  have hχ : χ≠1 := by rintro rfl; simp at h₂
  have hq₃ : 3≤q := by
    by_contra! hq'
    have hc : Fintype.card (DirichletCharacter ℂ q)≤1 := by
      rw [←Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ]
      interval_cases q <;> decide
    exact hχ (Fintype.card_le_one_iff.mp hc χ 1)
  let ℓ := Real.log (q:ℝ)
  have hℓ : 1≤ℓ := (Real.lt_log_iff_exp_lt (by positivity)).mpr (Real.exp_one_lt_three.trans_le (by exact_mod_cast hq₃)) |>.le
  have hℓ₀ : 0<ℓ := zero_lt_one.trans_le hℓ
  let u := η/ℓ
  let s := 1+u
  have hu : 0<u := div_pos hη hℓ₀
  have hu₁ : u≤1 := (div_le_one hℓ₀).mpr (hη₁.trans hℓ)
  have hs : 1<s := by dsimp [s]; linarith
  have hs₂ : s≤2 := by dsimp [s]; linarith
  have hqP : ℓ≤Real.log P := Real.log_le_log (by positivity) hq
  have hδ : 1-β≤u/10 := by
    have h : κ/Real.log P≤(η/10)/ℓ := (div_le_div_of_nonneg_right (min_le_right κ₀ (η/10)) hlogP.le).trans
      (div_le_div_of_nonneg_left (by positivity) hℓ₀ hqP)
    change κ/Real.log P ≤ (η/10)/ℓ at h
    dsimp only [u]; linarith only [hβ,h,show (η/10)/ℓ=(η/ℓ)/10 by ring]
  intro hzero
  obtain ⟨Z,hZ,hsel,hdisk⟩ := Goldbach.Siegel.dirichlet_disk_expansion hq₃ χ hχ
  have h₁ := Goldbach.SiegelDiskPole.logDeriv_re_lower χ.LFunction Z hs hβ₁ (fun ρ hρ => (hZ ρ hρ).le)
    (fun hh => hsel β hh hβ₁ hzero) (hdisk s hs hs₂)
  obtain ⟨V,hV,_,hdisc⟩ := Goldbach.Siegel.dirichlet_disk_expansion hq₃ (χ^2) h₂
  have hnr := (Complex.abs_re_le_norm _).trans (hdisc s hs hs₂)
  rw [Complex.sub_re,Complex.re_sum] at hnr
  have hpos := sum_nonneg (s:=V) (fun ρ hρ => Goldbach.SiegelDiskPole.poleTerm_re_nonneg
    (χ^2).LFunction ((hV ρ hρ).le.trans hs.le))
  have hsq : -(M*ℓ) ≤ (logDeriv (χ^2).LFunction (s:ℂ)).re := by
    exact le_trans (by linarith only [hpos,(abs_le.mp hnr).1] :
      -(130200*2501*Real.log (q:ℝ))≤(logDeriv (χ^2).LFunction (s:ℂ)).re) le_rfl
  have htrig := mangoldt_trig_nonneg χ hs
  have h4 : 4/(s-β) ≤ 3/(s-1)+A*ℓ := by
    change (s-β)⁻¹-(M*ℓ+2)≤_ at h₁
    rw [←one_div] at h₁
    calc
      _ ≤ 3/(s-1)+5*M*ℓ+3*C+8 := by
        have hZeta := hζ s hs hs₂
        simp only [div_eq_mul_inv,one_mul,Complex.neg_re] at hZeta htrig h₁ ⊢
        linarith only [htrig,hZeta,h₁,hsq]
      _ ≤ _ := by dsimp only [A]; nlinarith only [mul_nonneg (by linarith : 0≤3*C+8) (sub_nonneg.mpr hℓ)]
  have hsb : 0<s-β := by linarith
  have hrel : 40/(11*u) ≤ 4/(s-β) := by
    apply (div_le_div_iff₀ (by positivity) hsb).mpr
    dsimp only [s]; linarith only [hδ]
  have hau : A*ℓ*u≤1/8 := by
    have he : A*ℓ*u=A/(8*(A+1)) := by dsimp only [u,η]; field_simp
    rw [he]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have h := mul_le_mul_of_nonneg_right (hrel.trans h4) hu.le
  have hsu : s-1=u := by dsimp only [s]; ring
  rw [hsu,add_mul,div_mul_cancel₀ _ hu.ne',show 40/(11*u)*u=40/11 by field_simp] at h
  linarith only [h,hau]

/-- At the power scales of the two-form comparison, the exceptional real
character is excluded with the same quality at every large N. -/
theorem unexceptional_chen_scales (quality d₀ : ℝ) (hqualitypos : 0<quality) (hd₀ : 0<d₀) :
    ∃ δ : ℝ, 0<δ ∧ δ<d₀ ∧ 0<quality*δ^2 ∧ quality*δ^2<1 ∧ ∀ᶠ N : ℕ in atTop,
      let R := (N:ℝ)^(δ^3)
      let P := (N:ℝ)^δ
      let D := (N:ℝ)^(δ^3/100)
      3≤R^2 ∧ Real.exp (Real.sqrt (Real.log N))≤R^40 ∧ R^40≤P ∧ P≤(N:ℝ)^(1/5:ℝ) ∧
      D*((N:ℝ)*R^(-(1/3:ℝ)))≤(N:ℝ)^(1-δ^3/4) ∧
      ∀ (q : ℕ) [NeZero q], (q:ℝ)≤R^2 → ∀ (χ : DirichletCharacter ℂ q) (β : ℝ),
        1-quality*δ^2/Real.log (R^2)≤β → β<1 → χ.LFunction (β:ℂ)≠0 := by
  obtain ⟨κ,hκ,hκ₁,hZ⟩ := no_real_exceptional_zero
  let δ := min (d₀/2) (min (1/10) (κ/(quality+1)))
  have hδ : 0<δ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hδ₀ := min_le_left (d₀/2) (min (1/10) (κ/(quality+1)))
  have hδs : δ≤1/10 := (min_le_right ..).trans (min_le_left ..)
  have hδκ : δ≤κ/(quality+1) := (min_le_right ..).trans (min_le_right ..)
  have hquality : quality*δ^2≤κ := by
    have he := (le_div_iff₀ (by positivity : 0<quality+1)).mp hδκ
    nlinarith only [he,hδ,mul_nonneg (mul_nonneg hqualitypos.le hδ.le) (by linarith : 0≤1-δ)]
  refine ⟨δ,hδ,(show δ≤d₀/2 from hδ₀).trans_lt (by linarith),by positivity,hquality.trans_lt hκ₁,?_⟩
  let γ := 40*δ^3
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hℓ := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ((1/γ)^2)
  have hR := ((tendsto_rpow_atTop (by positivity : 0<δ^3)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  filter_upwards [hℓ,hR,eventually_ge_atTop (2:ℕ)] with N hlog hR hN
  let R := (N:ℝ)^(δ^3)
  have hx : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hx₀ := zero_lt_one.trans_le hx
  have ht : 0≤Real.log (N:ℝ) := Real.log_nonneg hx
  change 2≤R at hR
  change (1/γ)^2≤Real.log (N:ℝ) at hlog
  have hlev : 3≤R^2 := by nlinarith only [hR,sq_nonneg (R-2)]
  dsimp only
  refine ⟨hlev,?_,?_,Real.rpow_le_rpow_of_exponent_le hx (by linarith),?_,?_⟩
  · have hs := Real.sqrt_le_sqrt hlog
    rw [Real.sqrt_sq (by positivity : 0≤1/γ)] at hs
    have hp : 1≤γ*Real.sqrt (Real.log (N:ℝ)) := by
      have := (div_le_iff₀ hγ).mp hs; linarith
    have hmul := mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg (Real.log (N:ℝ)))
    rw [one_mul,mul_assoc,←sq,Real.sq_sqrt ht] at hmul
    rw [←Real.rpow_mul_natCast hx₀.le,Real.rpow_def_of_pos hx₀]
    apply Real.exp_le_exp.mpr
    dsimp only [γ] at hmul
    push_cast; linarith
  · rw [←Real.rpow_mul_natCast hx₀.le]
    apply Real.rpow_le_rpow_of_exponent_le hx
    have hsq := pow_le_pow_left₀ hδ.le hδs 2
    have h := mul_le_mul_of_nonneg_right hsq hδ.le
    norm_num at h ⊢
    nlinarith only [h,hδ]
  · rw [←Real.rpow_mul hx₀.le,show (N:ℝ)*(N:ℝ)^(δ^3 * -(1/3:ℝ))=(N:ℝ)^(1+δ^3 * -(1/3:ℝ)) by rw [Real.rpow_add hx₀,Real.rpow_one],←Real.rpow_add hx₀]
    apply Real.rpow_le_rpow_of_exponent_le hx
    nlinarith only [pow_pos hδ 3]
  · intro q _ hq χ β hβ hβ₁
    apply hZ (R^2) hlev q hq χ β _ hβ₁
    exact (sub_le_sub_left (div_le_div_of_nonneg_right hquality (Real.log_nonneg (by linarith))) 1).trans hβ

end CommonModel

namespace SwitchedArcs

open Finset Filter OAI.Problem337

/-- Products indexed by their least prime factor.  The upper bound on the
prime in a column enforces the order even when the prime occurs repeatedly. -/
private def roughRows (X z j : ℕ) : Finset (ℕ × ℕ) :=
  (Icc (2^j) (shellTop X z j) ×ˢ Icc 1 (pairTop X z j)).filter fun v =>
    v.1.Prime ∧ z < v.1 ∧ 2 ≤ v.2 ∧ v.1 ≤ v.2.minFac ∧ v.1*v.2 ≤ X

private theorem ordered_minFac {p t : ℕ} (hp : p.Prime) (ht : 2≤t) (hle : p≤t.minFac) :
    (p*t).minFac = p := by
  have hprod : 1<p*t := by nlinarith [Nat.mul_le_mul hp.two_le ht]
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right ..))
  apply (Nat.le_minFac.mpr ?_).resolve_left (by omega : p*t≠1)
  intro v hv hd
  rcases hv.dvd_mul.mp hd with h|h
  · exact ((Nat.prime_dvd_prime_iff_eq hv hp).mp h).symm.le
  · exact hle.trans (Nat.minFac_le_of_dvd hv.two_le h)

private theorem roughRows_injective (X z j : ℕ) :
    Set.InjOn (fun v : ℕ × ℕ => v.1*v.2) (roughRows X z j : Set (ℕ × ℕ)) := by
  rintro ⟨p,t⟩ h ⟨p',t'⟩ h' he
  obtain ⟨_,hp,_,ht,hpt,_⟩ := mem_filter.mp h
  obtain ⟨_,hp',_,ht',hpt',_⟩ := mem_filter.mp h'
  change p*t=p'*t' at he
  have hem := congrArg Nat.minFac he
  rw [ordered_minFac hp ht hpt,ordered_minFac hp' ht' hpt'] at hem
  change p=p' at hem
  subst p'
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp.pos he)

/-- Every composite integer whose least prime is larger than the sifting
cutoff occurs in precisely one block and one column. -/
private theorem rough_shell (X z j : ℕ) :
    ((Icc 2 X).filter (fun k => ¬ k.Prime ∧ z<k.minFac)).filter
      (fun k => Nat.log 2 k.minFac = j) =
    (roughRows X z j).image (fun v => v.1*v.2) := by
  ext k
  constructor
  · intro hk
    obtain ⟨hk,hj⟩ := mem_filter.mp hk
    obtain ⟨hk,hnp,hz⟩ := mem_filter.mp hk
    obtain ⟨hk₂,hkX⟩ := mem_Icc.mp hk
    let p := k.minFac
    let t := k/p
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have he : p*t=k := Nat.mul_div_cancel' (Nat.minFac_dvd k)
    have ht : p≤t := Nat.minFac_le_div (by omega) hnp
    have ht₂ := hp.two_le.trans ht
    have hdt : t∣k := he ▸ dvd_mul_left t p
    have hpt : p≤t.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : t≠1)).two_le
      ((Nat.minFac_dvd t).trans hdt)
    have hj' := (Nat.log_eq_iff (Or.inr ⟨by decide,hp.ne_zero⟩)).mp hj
    change 2^j≤p ∧ p<2^(j+1) at hj'
    have hz' : z+1≤p := hz
    have hpZ := (Nat.le_div_iff_mul_le (Nat.succ_pos z)).mpr
      ((Nat.mul_le_mul_left p (hz'.trans ht)).trans (he.le.trans hkX))
    have htZ := (Nat.le_div_iff_mul_le (Nat.succ_pos z)).mpr
      ((Nat.mul_le_mul_left t hz').trans ((mul_comm t p).le.trans (he.le.trans hkX)))
    have htJ := (Nat.le_div_iff_mul_le (by positivity : 0<2^j)).mpr
      ((Nat.mul_le_mul_left t hj'.1).trans ((mul_comm t p).le.trans (he.le.trans hkX)))
    refine mem_image.mpr ⟨⟨p,t⟩,mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨hj'.1,le_min (by omega) hpZ⟩,mem_Icc.mpr ⟨by omega,le_min htJ htZ⟩⟩,
      hp,hz,ht₂,hpt,he.le.trans hkX⟩,he⟩
  · intro hk
    obtain ⟨⟨p,t⟩,h,rfl⟩ := mem_image.mp hk
    obtain ⟨h,hp,hz,ht,hpt,hX⟩ := mem_filter.mp h
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp (mem_product.mp h).1
    dsimp only at hp hz ht hpt hlo hhi
    have hpow := hhi.trans (min_le_left (2^(j+1)-1) (X/(z+1)))
    change p*t≤X at hX
    have hgt : p<p*t := by nlinarith [Nat.mul_le_mul_left p ht,hp.two_le]
    have hfac := ordered_minFac hp ht hpt
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le.trans hgt.le,hX⟩,
      (Nat.not_prime_iff_minFac_lt (hp.two_le.trans hgt.le)).mpr (by simpa only [hfac] using hgt),by simpa only [hfac] using hz⟩,?_⟩
    rw [hfac]
    apply (Nat.log_eq_iff (Or.inr ⟨by decide,hp.ne_zero⟩)).mpr
    have hpos : 0<(2:ℕ)^(j+1) := pow_pos (by decide) _
    exact ⟨hlo, by omega⟩


private theorem rough_shell_minor (X z j : ℕ) (θ : ℝ) (a : ℤ) (q : ℕ)
    (hq : 0<q) (hc : IsCoprime a (q:ℤ)) (ha : |θ-(a:ℝ)/q|≤1/(q:ℝ)^2)
    (Y : ℝ) (hY : 0<Y) (hz : Y≤(z+1:ℕ)) (hl : Y≤q) (hr : (q:ℝ)≤X/Y) :
    ‖∑ k ∈ (roughRows X z j).image (fun v => v.1*v.2), HyperbolaCorrelation.phase (θ*k)‖^2 ≤
      120*(X:ℝ)^2*(1+Real.log (2*(q:ℝ)))/Y := by
  let L := 2^j
  let U := shellTop X z j
  let V := pairTop X z j
  let s := Icc 1 V
  let f := fun p : ℕ => if p.Prime then (1:ℂ) else 0
  let g := fun t : ℕ => if 2≤t then (1:ℂ) else 0
  let u := fun t : ℕ => min t.minFac (X/t)
  let M := ((U+1-L:ℕ):ℝ)
  have he : (∑ k ∈ (roughRows X z j).image (fun v => v.1*v.2), HyperbolaCorrelation.phase (θ*k)) =
      ∑ p ∈ Icc L U, f p * ∑ t ∈ s, g t * clippedColumn θ (fun _ => z+1) u p t := by
    rw [sum_image (roughRows_injective ..),roughRows,sum_filter,sum_product]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    have ht₀ : 0<t := (mem_Icc.mp ht).1
    simp only [clippedColumn,u,le_min_iff,Nat.le_div_iff_mul_le ht₀]
    by_cases hp : p.Prime <;> by_cases ht₂ : 2≤t <;> by_cases hz' : z<p <;>
      by_cases ho : p≤t.minFac <;> by_cases hx : p*t≤X <;>
      simp [f,g,hp,ht₂,hz',ho,hx,Nat.succ_le_iff,Nat.cast_mul,mul_assoc] <;> omega
  have hI : s ⊆ Ico 1 (1+V) := by intro t ht; have := mem_Icc.mp ht; exact mem_Ico.mpr ⟨this.1,by omega⟩
  have hf : (∑ p ∈ Icc L U, ‖f p‖^2)≤M := calc
    _ ≤ ∑ _p ∈ Icc L U, (1:ℝ) := sum_le_sum (fun p _ => by by_cases hp : p.Prime <;> simp [f,hp])
    _ = M := by simp [M,Nat.card_Icc]
  have hg : (∑ t ∈ s, ‖g t‖^2)≤(V:ℝ) := calc
    _ ≤ ∑ _t ∈ s, (1:ℝ) := sum_le_sum (fun t _ => by by_cases ht : 2≤t <;> simp [g,ht])
    _ = (V:ℝ) := by simp [s,Nat.card_Icc]
  have hqr : (1:ℝ)≤q := by exact_mod_cast hq
  have hlog : 0≤1+Real.log (2*(q:ℝ)) := by linarith [Real.log_nonneg (show (1:ℝ)≤2*q by linarith)]
  have hM₀ : 0≤M := Nat.cast_nonneg _
  obtain ⟨hM,hK,hMK⟩ := shell_dimensions X z j Y hY hz
  rw [he]
  apply (clipped_minor_energy θ a q hq hc ha (fun _ => z+1) u L U 1 V s hI f g).trans
  apply le_trans _ (denominator_energy_cost X q M V Y hM₀ (Nat.cast_nonneg _) hq hY hl hr hM hK hMK)
  change _≤M*((2*(V:ℝ)/q+1)*(2*M+4*(q:ℝ)*(1+Real.log (2*(q:ℝ)))))*(V:ℝ)
  gcongr

/-- Minor-arc estimate for all composite rough integers, with multiplicities
in their prime factorizations allowed.  The cutoff and denominator vary independently. -/
theorem rough_composite_minor (X z : ℕ) (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0<q)
    (hc : IsCoprime a (q:ℤ)) (ha : |θ-(a:ℝ)/q|≤1/(q:ℝ)^2)
    (Y : ℝ) (hY : 0<Y) (hz : Y≤(z+1:ℕ)) (hl : Y≤q) (hr : (q:ℝ)≤X/Y) :
    ‖∑ k ∈ (Icc 2 X).filter (fun k => ¬ k.Prime ∧ z<k.minFac), HyperbolaCorrelation.phase (θ*k)‖^2 ≤
      ((Nat.log 2 X+1:ℕ):ℝ)^2*(120*(X:ℝ)^2*(1+Real.log (2*(q:ℝ)))/Y) := by
  let J := range (Nat.log 2 X+1)
  let A := (Icc 2 X).filter (fun k => ¬ k.Prime ∧ z<k.minFac)
  let B := 120*(X:ℝ)^2*(1+Real.log (2*(q:ℝ)))/Y
  have hq' : (1:ℝ)≤q := by exact_mod_cast hq
  have hlog : 0≤1+Real.log (2*(q:ℝ)) := by linarith [Real.log_nonneg (show (1:ℝ)≤2*q by linarith)]
  have hB : 0≤B := by dsimp [B]; positivity
  have hj (k : ℕ) (hk : k∈A) : Nat.log 2 k.minFac∈J := by
    obtain ⟨h₂,hX⟩ := mem_Icc.mp (mem_filter.mp hk).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right ((Nat.minFac_le (by omega)).trans hX)))
  have hnorm : ‖∑ k ∈ A, HyperbolaCorrelation.phase (θ*k)‖ ≤ ((Nat.log 2 X+1:ℕ):ℝ)*Real.sqrt B := by
    rw [←sum_fiberwise_of_maps_to hj]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _j ∈ J, Real.sqrt B := by
        apply sum_le_sum
        intro j _
        rw [show A.filter (fun k => Nat.log 2 k.minFac=j)=_ from rough_shell X z j]
        exact (Real.le_sqrt (norm_nonneg _) hB).mpr (rough_shell_minor X z j θ a q hq hc ha Y hY hz hl hr)
      _ = _ := by simp [J]
  simpa only [B,mul_pow,Real.sq_sqrt hB] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2


private def primePrefix (θ : ℝ) (t : ℕ) : ℂ :=
  ∑ k ∈ Ioc 0 t, PrimeFourier.logPrime k * HyperbolaCorrelation.phase (θ*k)

/-- A uniform bound on prime prefixes throughout the same dyadic interval. -/
private theorem prime_prefix_bound (θ : ℝ) (a : ℤ) (q L X : ℕ)
    (hq : 0<q) (hc : IsCoprime a (q:ℤ)) (ha : |θ-(a:ℝ)/q|≤1/(q:ℝ)^2)
    (hqL : q≤L) (hp : 2≤(L:ℝ)^(2/5:ℝ)) (hlog : 1≤Real.log L)
    {t : ℕ} (ht : L≤t) (htX : t≤X) :
    ‖primePrefix θ t‖ ≤ 16200*(Real.log X)^4*Vaughan.approximationEnvelope X q +
      2*Real.sqrt X*Real.log X := by
  let P := fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0
  let V := Vaughan.weightedSum (Ioc 0 t) (fun k => VaughanBilinear.phase (θ*k)) ArithmeticFunction.vonMangoldt
  have hnon (k : ℕ) : 0≤ArithmeticFunction.vonMangoldt k-P k := by
    by_cases h : k.Prime <;> simp [P,h,ArithmeticFunction.vonMangoldt_apply_prime]
  have hnear : ‖V-primePrefix θ t‖≤2*Real.sqrt t*Real.log t := by
    have he : V-primePrefix θ t =
        ∑ k ∈ Ioc 0 t, ((ArithmeticFunction.vonMangoldt k-P k:ℝ):ℂ)*HyperbolaCorrelation.phase (θ*k) := by
      dsimp only [V,Vaughan.weightedSum,primePrefix]
      rw [←sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      by_cases h : k.Prime <;> simp [HyperbolaCorrelation.phase_eq_vaughan,P,PrimeFourier.logPrime,h,sub_mul]
    rw [he]
    apply (norm_sum_le ..).trans
    simp only [norm_mul,HyperbolaCorrelation.norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hnon _),sum_sub_distrib]
    have he' : (∑ k ∈ Ioc 0 t, ArithmeticFunction.vonMangoldt k) - (∑ k ∈ Ioc 0 t, P k) =
        Chebyshev.psi t-Chebyshev.theta t := by simp [Chebyshev.psi,Chebyshev.theta,P,sum_filter]
    rw [he']
    exact Chebyshev.psi_sub_theta_le (by exact_mod_cast (hq.trans_le (hqL.trans ht)))
  have htr : (0:ℝ)<t := Nat.cast_pos.mpr (hq.trans_le (hqL.trans ht))
  have htX' : (t:ℝ)≤X := by exact_mod_cast htX
  have hL' : (0:ℝ)<L := by exact_mod_cast hq.trans_le hqL
  have hl : 1≤Real.log (t:ℝ) := hlog.trans (Real.log_le_log hL' (by exact_mod_cast ht))
  have hlog' := Real.log_le_log htr htX'
  have hv := Vaughan.vonMangoldt_sum_log_bound θ a q hq hc ha t (hqL.trans ht)
    (hp.trans (Real.rpow_le_rpow hL'.le (by exact_mod_cast ht) (by norm_num))) hl
  have he : Vaughan.approximationEnvelope t q ≤ Vaughan.approximationEnvelope X q := by
    unfold Vaughan.approximationEnvelope
    gcongr
  calc
    ‖primePrefix θ t‖ ≤ ‖V‖+‖V-primePrefix θ t‖ := by
      calc
        _ = ‖V+(primePrefix θ t-V)‖ := by congr 1; abel
        _ ≤ ‖V‖+‖primePrefix θ t-V‖ := norm_add_le ..
        _ = _ := by rw [norm_sub_rev]
    _ ≤ (16200*(Real.log t)^4*Vaughan.approximationEnvelope t q) + 2*Real.sqrt t*Real.log t :=
      by linarith only [hv,hnear]
    _ ≤ _ := by
      have henv := Vaughan.approximationEnvelope_nonneg (t:ℝ) q htr.le
      have hl' : 0≤Real.log t := zero_le_one.trans hl
      gcongr

private theorem prime_abel (f F : ℕ → ℂ) {l u : ℕ} (h : l<u) :
    ∑ k ∈ Ioc l u, f k*(F k-F (k-1)) =
      f u*F u - f (l+1)*F l + ∑ k ∈ Ioc l (u-1), (f k-f (k+1))*F k := by
  induction u, h using Nat.le_induction with
  | base => simp [mul_sub]
  | succ u hu ih =>
    rw [sum_Ioc_succ_top (by omega : l≤u)]
    simp only [Nat.add_sub_cancel]
    have hs := sum_Ioc_succ_top (by omega : l≤u-1) (fun k => (f k-f (k+1))*F k)
    rw [Nat.sub_add_cancel (by omega : 1≤u)] at hs
    rw [ih,hs]
    ring

set_option maxHeartbeats 450000 in
private theorem prime_interval_bound (θ : ℝ) (a : ℤ) (q L X : ℕ)
    (hq : 0<q) (hc : IsCoprime a (q:ℤ)) (ha : |θ-(a:ℝ)/q|≤1/(q:ℝ)^2)
    (hqL : q≤L) (hp : 2≤(L:ℝ)^(2/5:ℝ)) (hlog : 1≤Real.log L) (hLX : L<X) :
    ‖∑ k ∈ (Ioc L X).filter Nat.Prime, HyperbolaCorrelation.phase (θ*k)‖ ≤
      2*(16200*(Real.log X)^4*Vaughan.approximationEnvelope X q + 2*Real.sqrt X*Real.log X) := by
  let u := fun t : ℕ => (Real.log (t:ℝ))⁻¹
  let F := primePrefix θ
  let B := 16200*(Real.log X)^4*Vaughan.approximationEnvelope X q + 2*Real.sqrt X*Real.log X
  have hL : 0<L := hq.trans_le hqL
  have hL' : (0:ℝ)<L := Nat.cast_pos.mpr hL
  have hd {i j : ℕ} (hi : L ≤ i) (hij : i ≤ j) : u j≤u i :=
    inv_anti₀ (zero_lt_one.trans_le (hlog.trans (Real.log_le_log hL' (by exact_mod_cast hi))))
      (Real.log_le_log (Nat.cast_pos.mpr (hL.trans_le hi)) (by exact_mod_cast hij))
  have hu (k : ℕ) : 0≤u k := inv_nonneg.mpr (Real.log_natCast_nonneg k)
  have hF (k : ℕ) (hk : k∈Icc L X) : ‖F k‖≤B := prime_prefix_bound θ a q L X hq hc ha hqL hp hlog
    (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
  have hincr (k : ℕ) (hk : k∈Ioc L X) : F k-F (k-1) = PrimeFourier.logPrime k*HyperbolaCorrelation.phase (θ*k) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := (mem_Ioc.mp hk).1; omega : k≠0)
    simp only [F,primePrefix,Nat.succ_eq_add_one,Nat.add_sub_cancel,sum_Ioc_succ_top (Nat.zero_le _),add_sub_cancel_left]
  have he : (∑ k ∈ (Ioc L X).filter Nat.Prime, HyperbolaCorrelation.phase (θ*k)) =
      ∑ k ∈ Ioc L X, (u k:ℂ)*(F k-F (k-1)) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro k hk
    rw [hincr k hk]
    by_cases h : k.Prime
    · have hℓ : Real.log (k:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast h.one_lt)).ne'
      have hcℓ : ((Real.log (k:ℝ):ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hℓ
      simp only [PrimeFourier.logPrime,h,ite_true,u,Complex.ofReal_inv,←mul_assoc,inv_mul_cancel₀ hcℓ,one_mul]
    · simp [PrimeFourier.logPrime,h]
  rw [he,prime_abel _ _ hLX]
  let I := Ioc L (X-1)
  have diff (k : ℕ) (hk : k∈I) : 0≤u k-u (k+1) := sub_nonneg.mpr (hd (mem_Ioc.mp hk).1.le (by omega))
  have htail : ‖∑ k ∈ I, ((u k:ℂ)-(u (k+1):ℂ))*F k‖ ≤ (u (L+1)-u X)*B := by
    have he' : ∑ k ∈ I, (u k-u (k+1)) = u (L+1)-u X := by
      dsimp only [I]
      rw [←Ico_add_one_add_one_eq_Ioc,Nat.sub_add_cancel (by omega : 1≤X)]
      simpa only [neg_sub_neg] using sum_Ico_sub (fun k => -u k) (by omega : L+1≤X)
    apply (norm_sum_le ..).trans
    rw [←he',sum_mul]
    apply sum_le_sum
    intro k hk
    rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (diff k hk)]
    exact mul_le_mul_of_nonneg_left (hF k (mem_Icc.mpr (by have hk' : L<k ∧ k≤X-1 := mem_Ioc.mp hk; omega))) (diff k hk)
  have hX := hF X (mem_Icc.mpr ⟨hLX.le,le_rfl⟩)
  have hl' := hF L (mem_Icc.mpr ⟨le_rfl,hLX.le⟩)
  have hcap : u (L+1)≤1 := (hd le_rfl (by omega : L≤L+1)).trans (inv_le_one_of_one_le₀ hlog)
  have hB : 0≤B := (norm_nonneg _).trans hX
  have ht := (norm_add_le ((u X:ℂ)*F X-(u (L+1):ℂ)*F L) _).trans (add_le_add (norm_sub_le ((u X:ℂ)*F X) ((u (L+1):ℂ)*F L)) htail)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hu _)] at ht
  apply ht.trans
  calc
    _ ≤ u X*B + u (L+1)*B + (u (L+1)-u X)*B :=
      by linarith only [mul_le_mul_of_nonneg_left hX (hu X),mul_le_mul_of_nonneg_left hl' (hu (L+1))]
    _ = 2*u (L+1)*B := by ring
    _ ≤ 2*B := by nlinarith only [mul_le_mul_of_nonneg_right hcap hB]


/-- The normalized one-variable Cramér weight with the repository's inclusive cutoff. -/
def cramer (z k : ℕ) : ℝ :=
  if ∀ p ∈ FareyBrun.primes z, ¬p∣k then (RoughModel.primeSurvival z)⁻¹ else 0

theorem modelWeight_eq_cramer_pair (N z k : ℕ) :
    RoughModel.modelWeight N z k = if N/2<k ∧ k≤N then cramer z k*cramer z (k+2) else 0 := by
  have he : RoughModel.Sifted z k ↔
      (∀ p ∈ FareyBrun.primes z, ¬p∣k) ∧ (∀ p ∈ FareyBrun.primes z, ¬p∣k+2) := by
    simp only [RoughModel.Sifted,←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_ofNat,forall_and]
  by_cases hw : N/2<k ∧ k≤N
  · by_cases hp : ∀ p ∈ FareyBrun.primes z, ¬p∣k <;>
      by_cases hs : ∀ p ∈ FareyBrun.primes z, ¬p∣k+2 <;>
      simp only [RoughModel.modelWeight,cramer,he,hw.1,hw.2,hp,hs,true_and,ite_true,sq,and_true,and_false,false_and,ite_false,mul_zero,zero_mul] <;> split_ifs <;> first | rfl | contradiction | tauto
  · simp [RoughModel.modelWeight,cramer,←and_assoc,hw]

private theorem rough_iff_minFac {k z : ℕ} (hk : 2≤k) :
    (∀ p ∈ FareyBrun.primes z, ¬p∣k) ↔ z<k.minFac := by
  constructor
  · intro h
    by_contra! hle
    have hp := Nat.minFac_prime (by omega : k≠1)
    exact h k.minFac (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hle⟩,hp⟩) (Nat.minFac_dvd k)
  · intro h p hp hd
    obtain ⟨hi,hh⟩ := mem_filter.mp hp
    exact (not_le_of_gt h) ((Nat.minFac_le_of_dvd hh.two_le hd).trans (mem_Icc.mp hi).2)

private theorem norm_interval_of_prefix {P : ℕ → Prop} [DecidablePred P] (g : ℕ → ℂ)
    {l L X : ℕ} (hl : l≤L) (hLX : L≤X) {B : ℝ}
    (h : ∀ t ∈ ({L,X}:Finset ℕ), ‖∑ k ∈ (Icc l t).filter P, g k‖≤B) :
    ‖∑ k ∈ (Ioc L X).filter P, g k‖ ≤ 2*B := by
  let F := fun k => if P k then g k else 0
  have he : (∑ k ∈ Icc l L, F k)+(∑ k ∈ Ioc L X, F k)=∑ k ∈ Icc l X, F k := by
    have hu : Icc l L ∪ Ioc L X=Icc l X := by ext k; simp only [mem_union,mem_Icc,mem_Ioc]; omega
    have hd : Disjoint (Icc l L) (Ioc L X) := disjoint_left.mpr
      (fun k hk hk' => (not_lt_of_ge (mem_Icc.mp hk).2) (mem_Ioc.mp hk').1)
    rw [←hu,sum_union hd]
  have hd := eq_sub_of_add_eq' he
  rw [sum_filter]
  change ‖∑ k ∈ Ioc L X, F k‖ ≤ 2*B
  rw [hd]
  have h₁ := h L (by simp)
  have h₂ := h X (by simp)
  rw [sum_filter] at h₁ h₂
  exact (norm_sub_le ..).trans (by dsimp only [F]; linarith only [h₁,h₂])

private def minorLog (X : ℕ) : ℝ := 1+(Nat.log 2 X:ℝ)+Real.log (2*(X:ℝ))

private theorem minor_log_bounds {t X q : ℕ} (ht : 0<t) (htX : t≤X) (hq : 0<q) (hqX : q≤X) :
    1≤ minorLog X ∧ 1+(Nat.log 2 t:ℝ)≤ minorLog X ∧
    1+Real.log (2*(q:ℝ))≤ minorLog X ∧ Real.log (t:ℝ)≤ minorLog X := by
  have hXr : (1:ℝ)≤X := by exact_mod_cast ht.trans_le htX
  have hqr : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have hx : 0≤Real.log (2*(X:ℝ)) := Real.log_nonneg (by linarith)
  have hj : (Nat.log 2 t:ℝ)≤Nat.log 2 X := by exact_mod_cast Nat.log_mono_right htX
  have hqlog := Real.log_le_log (show 0<2*(q:ℝ) by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hqX : (q:ℝ)≤X) (by norm_num : (0:ℝ)≤2))
  have htX' : (t:ℝ)≤X := by exact_mod_cast htX
  have htlog := Real.log_le_log (Nat.cast_pos.mpr ht : (0:ℝ)<t)
    (show (t:ℝ)≤2*X by linarith only [htX',hXr])
  dsimp [minorLog]
  exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X)],by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X)],by linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X)]⟩

/-- A common envelope for the prime, triple, and rough-composite transforms on
the full intermediate-denominator range. -/
def minorBudget (X : ℕ) (Y : ℝ) := 100000*(minorLog X)^4*((X:ℝ)/Real.sqrt Y)

private theorem prefix_energy_budget {t X q : ℕ} {Y : ℝ} {v : ℂ}
    (ht : 0<t) (htX : t≤X) (hq : 0<q) (hqX : q≤X) (hY : 0<Y)
    (hv : ‖v‖^2 ≤ ((Nat.log 2 t+1:ℕ):ℝ)^2*(120*(t:ℝ)^2*(1+Real.log (2*(q:ℝ)))/Y)) :
    ‖v‖ ≤ minorBudget X Y := by
  obtain ⟨hM,hj,hl,_⟩ := minor_log_bounds ht htX hq hqX
  let M := minorLog X
  have hMp : 0<M := zero_lt_one.trans_le hM
  have htr : (t:ℝ)≤X := by exact_mod_cast htX
  have hj' : ((Nat.log 2 t+1:ℕ):ℝ)≤M := by push_cast; linarith only [hj]
  have hqr : (1:ℝ)≤ q := by exact_mod_cast hq
  have hr : 0≤1+Real.log (2*(q:ℝ)) := by linarith [Real.log_nonneg (show (1:ℝ)≤2*q by linarith)]
  have hsq : ‖v‖^2 ≤ (12*M^2*((X:ℝ)/Real.sqrt Y))^2 := calc
    ‖v‖^2 ≤ _ := hv
    _ ≤ M^2*(120*(X:ℝ)^2*M/Y) := by gcongr
    _ ≤ _ := by
      rw [mul_pow,mul_pow,div_pow,Real.sq_sqrt hY.le]
      field_simp
      have ht : 120≤144*M := by dsimp only [M]; linarith only [hM]
      nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (X:ℝ))]
  have hb := (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp hsq
  apply hb.trans
  dsimp only [minorBudget]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := pow_le_pow_right₀ hM (by decide : 2≤4)
  change 12*M^2≤100000*M^4
  linarith only [h,pow_nonneg hMp.le 4]


private theorem prime_cost_budget {X q : ℕ} {Y : ℝ} (hX : 0<X) (hq : 0<q) (hY : 1≤Y)
    (hl : Y≤q) (hr : (q:ℝ)≤X/Y) (hscale : Real.sqrt Y≤(X:ℝ)^(1/5:ℝ)) :
    2*(16200*(Real.log X)^4*Vaughan.approximationEnvelope X q + 2*Real.sqrt X*Real.log X)
      ≤ minorBudget X Y := by
  let M := minorLog X
  let T := (X:ℝ)/Real.sqrt Y
  have hY₀ := zero_lt_one.trans_le hY
  have hy := Real.sqrt_pos.mpr hY₀
  have hqX : (q:ℝ)≤X := hr.trans (div_le_self (Nat.cast_nonneg _) hY)
  have hx : (0:ℝ)<X := Nat.cast_pos.mpr hX
  obtain ⟨hM,_,_,hlog⟩ := minor_log_bounds hX le_rfl hq (by exact_mod_cast hqX)
  have hMp : 0≤M := zero_le_one.trans hM
  have hT : 0≤T := by dsimp [T]; positivity
  have he₁ : (X:ℝ)/Real.sqrt q≤T :=
    div_le_div_of_nonneg_left hx.le hy (Real.sqrt_le_sqrt hl)
  have he₂ : (X:ℝ)^(4/5:ℝ)≤T := by
    apply (le_div_iff₀ hy).mpr
    calc
      _ ≤ (X:ℝ)^(4/5:ℝ)*X^(1/5:ℝ) := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by rw [←Real.rpow_add hx]; norm_num
  have he₃ : Real.sqrt ((X:ℝ)*q)≤T := by
    apply (le_div_iff₀ hy).mpr
    rw [←Real.sqrt_mul (by positivity),Real.sqrt_le_left hx.le]
    have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ hY₀).mp hr) hx.le
    linarith only [show (X:ℝ)*q*Y≤X*X by simpa only [mul_assoc] using h]
  have hq' : (1:ℝ)≤q := by exact_mod_cast hq
  have hsqrt : Real.sqrt (X:ℝ)≤T := (Real.sqrt_le_sqrt (le_mul_of_one_le_right hx.le hq')).trans he₃
  have hv : Vaughan.approximationEnvelope X q≤3*T := by
    dsimp only [Vaughan.approximationEnvelope]
    linarith only [he₁,he₂,he₃]
  have h4 : 0≤M^4 := pow_nonneg hMp _
  have h14 : M≤M^4 := by simpa only [pow_one] using pow_le_pow_right₀ hM (by decide : 1≤4)
  have hℓ : 0≤Real.log (X:ℝ) := Real.log_natCast_nonneg _
  change 2*_≤100000*M^4*T
  have hmain := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ hlog 4)
    (by norm_num : (0:ℝ)≤16200)) hv (Vaughan.approximationEnvelope_nonneg X q hx.le) (by positivity)
  have herr := mul_le_mul hsqrt (hlog.trans h14) hℓ hT
  nlinarith only [hmain,herr,mul_nonneg h4 hT]

private theorem minorBudget_mono {X N : ℕ} (hX : 0<X) (hXN : X≤N) (Y : ℝ) :
    minorBudget X Y≤ minorBudget N Y := by
  have hx : (0:ℝ)<X := Nat.cast_pos.mpr hX
  have he : (X:ℝ)≤N := by exact_mod_cast hXN
  have hlog : minorLog X≤ minorLog N := by
    dsimp only [minorLog]
    gcongr
  have hpos : 0≤ minorLog X := zero_le_one.trans (minor_log_bounds hX le_rfl hX le_rfl).1
  dsimp only [minorBudget]
  gcongr

private theorem spectrum_interval {P : ℕ → Prop} [DecidablePred P] (l L X : ℕ) (θ : ℝ)
    (q : ℕ) (Y : ℝ) (hlL : l≤L) (hLX : L≤X) (hq : 0<q) (hY : 1≤Y)
    (hr : (q:ℝ)≤L/Y)
    (h : ∀ t ∈ ({L,X}:Finset ℕ), ‖∑ k ∈ (Icc l t).filter P, HyperbolaCorrelation.phase (θ*k)‖^2 ≤
      ((Nat.log 2 t+1:ℕ):ℝ)^2*(120*(t:ℝ)^2*(1+Real.log (2*(q:ℝ)))/Y)) :
    ‖∑ k ∈ (Ioc L X).filter P, HyperbolaCorrelation.phase (θ*k)‖ ≤ 2*minorBudget X Y := by
  have hqL : q≤L := by exact_mod_cast hr.trans (div_le_self (Nat.cast_nonneg _) hY)
  apply norm_interval_of_prefix _ hlL hLX
  intro t ht
  have ht' : t=L ∨ t=X := by simpa only [mem_insert,mem_singleton] using ht
  obtain ⟨htL,htX⟩ : L≤t ∧ t≤X := by rcases ht' with rfl | rfl <;> exact ⟨by omega,by omega⟩
  exact prefix_energy_budget (hq.trans_le (hqL.trans htL)) htX hq (hqL.trans hLX) (zero_lt_one.trans_le hY) (h t ht)

def phaseWindow (L X : ℕ) (θ : ℝ) (f : ℕ → ℝ) : ℂ :=
  ∑ k ∈ Ioc L X, (f k:ℂ)*HyperbolaCorrelation.phase (θ*k)

private theorem phaseWindow_indicator (L X : ℕ) (θ : ℝ) (P : ℕ → Prop) [DecidablePred P] :
    phaseWindow L X θ (fun k => if P k then 1 else 0) =
      ∑ k ∈ (Ioc L X).filter P, HyperbolaCorrelation.phase (θ*k) := by
  rw [phaseWindow,sum_filter]
  apply sum_congr rfl
  intro k _
  by_cases h : P k <;> simp [h]

/-- Genuine one-variable inputs for the common model, uniformly for every reduced
denominator between Y and L/Y. Both of the switched triple ranges are included. -/
theorem joint_minor_inputs (L X z : ℕ) (θ : ℝ) (a : ℤ) (q : ℕ) (Y : ℝ)
    (hq : 0<q) (hc : IsCoprime a (q:ℤ)) (ha : |θ-(a:ℝ)/q|≤1/(q:ℝ)^2)
    (hY : 1≤Y) (hl : Y≤q) (hr : (q:ℝ)≤L/Y) (hz : Y≤(z+1:ℕ))
    (hL : 2≤L) (hzL : z≤L) (hLX : L<X) (hp : 2≤(L:ℝ)^(2/5:ℝ)) (hlog : 1≤Real.log L)
    (hscale : Real.sqrt Y≤(X:ℝ)^(1/5:ℝ)) :
    let B := minorBudget X Y
    ‖phaseWindow L X θ (fun k => if k.Prime then 1 else 0)‖ ≤ B ∧
    ‖phaseWindow L X θ (cramer z)‖ ≤ 3*|(RoughModel.primeSurvival z)⁻¹| *B ∧
    ∀ lo hi y : ℕ, Y≤(lo+1:ℕ) →
      ‖phaseWindow L X θ (fun k => if ChenSieve.triple lo hi y k then 1 else 0)‖ ≤ 2*B := by
  have hqL : q≤L := by exact_mod_cast hr.trans (div_le_self (Nat.cast_nonneg _) hY)
  have hY₀ := zero_lt_one.trans_le hY
  have hx : (L:ℝ)≤X := by exact_mod_cast hLX.le
  have hbound := (prime_interval_bound θ a q L X hq hc ha hqL hp hlog hLX).trans
    (prime_cost_budget (hq.trans_le (hqL.trans hLX.le)) hq hY hl (hr.trans (div_le_div_of_nonneg_right hx hY₀.le)) hscale)
  have den {t : ℕ} (ht : t∈({L,X}:Finset ℕ)) : (q:ℝ)≤t/Y := by
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact hr
    · exact hr.trans (div_le_div_of_nonneg_right hx hY₀.le)
  have hcomp := spectrum_interval (P:=fun k => ¬k.Prime ∧ z<k.minFac) 2 L X θ q Y hL hLX.le hq hY hr
    (fun t ht => rough_composite_minor t z θ a q hq hc ha Y hY₀ hz hl (den ht))
  dsimp only
  refine ⟨(phaseWindow_indicator L X θ Nat.Prime) ▸ hbound,?_,?_⟩
  · let c := (RoughModel.primeSurvival z)⁻¹
    have he : phaseWindow L X θ (cramer z) =
        (c:ℂ)*((∑ k ∈ (Ioc L X).filter Nat.Prime, HyperbolaCorrelation.phase (θ*k))+
          ∑ k ∈ (Ioc L X).filter (fun k => ¬k.Prime ∧ z<k.minFac), HyperbolaCorrelation.phase (θ*k)) := by
      rw [sum_filter,sum_filter,←sum_add_distrib,mul_sum]
      apply sum_congr rfl
      intro k hk
      have hk' := (mem_Ioc.mp hk).1
      by_cases h : k.Prime
      · have hs := (rough_iff_minFac (hL.trans hk'.le)).mpr (by rw [h.minFac_eq]; omega : z<k.minFac)
        simp only [cramer,if_pos hs,h,ite_true,not_true_eq_false,false_and,ite_false,add_zero,c]
      · simp only [cramer,rough_iff_minFac (hL.trans hk'.le),h,ite_false,not_false_eq_true,true_and,zero_add,c]
        split_ifs <;> simp
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ |c| *(minorBudget X Y+2*minorBudget X Y) := mul_le_mul_of_nonneg_left
        ((norm_add_le ..).trans (add_le_add hbound hcomp)) (abs_nonneg _)
      _ = _ := by ring
  · intro lo hi y hlo
    rw [phaseWindow_indicator]
    exact spectrum_interval 1 L X θ q Y (by omega) hLX.le hq hY hr (fun t ht =>
      full_triple_minor θ a q hq hc ha t lo hi y Y hY₀ hlo hl (den ht))


open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens in
theorem cramer_normalization_bound :
    ∃ C : ℝ, 0<C ∧ ∀ z X : ℕ, 2≤z → z≤X →
      |(RoughModel.primeSurvival z)⁻¹| ≤ C*(Real.log X)^2 := by
  obtain ⟨K,hK,h⟩ := mertensSecond
  let b := mertensSecondConstant+K/Real.log 2
  refine ⟨Real.exp (2*b),Real.exp_pos _,?_⟩
  intro z X hz hzX
  have hz' : (2:ℝ)≤z := by exact_mod_cast hz
  have hz₀ : (0:ℝ)<z := by linarith
  have hpos := Real.log_pos (show (1:ℝ)<z by linarith)
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have he : FareyBrun.primes z=primesUpTo z := by
    ext p
    simp only [FareyBrun.primes,mem_filter,mem_Icc,mem_primesUpTo]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.two_le,h.2⟩,h.1⟩⟩
  have hprod : RoughModel.primeSurvival z=primeProduct z := by simp only [RoughModel.primeSurvival,primeProduct,he,one_div]
  have hrec := (abs_le.mp (h (z:ℝ) hz')).2
  rw [Nat.floor_natCast] at hrec
  have hs : primeReciprocalSum z≤Real.log (Real.log z)+b := by
    have := div_le_div_of_nonneg_left hK.le h2 (Real.log_le_log (by norm_num) hz')
    dsimp only [b]; linarith
  have hp (p : ℕ) (h : p∈primesUpTo z) : -Real.log (1-1/(p:ℝ))≤2*(1/(p:ℝ)) := by
    have hpr := (mem_primesUpTo.mp h).1
    have hw : 0<1/(p:ℝ) := div_pos one_pos (Nat.cast_pos.mpr hpr.pos)
    have hh : 1/(p:ℝ)≤1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hpr.two_le)
    have hlow := (abs_le.mp (abs_log_one_sub_add_le hw hh)).1
    nlinarith only [hlow,mul_nonneg hw.le (sub_nonneg.mpr hh)]
  have hg : Real.log (primeProduct z)⁻¹≤2*(Real.log (Real.log z)+b) := by
    rw [Real.log_inv,log_primeProduct,←sum_neg_distrib]
    apply (sum_le_sum hp).trans
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left hs (by norm_num)
  rw [hprod,abs_of_pos (inv_pos.mpr (primeProduct_pos z))]
  calc
    _ ≤ Real.exp (2*(Real.log (Real.log z)+b)) := (Real.log_le_iff_le_exp (inv_pos.mpr (primeProduct_pos z))).mp hg
    _ = Real.exp (2*b)*(Real.log z)^2 := by
      rw [mul_add,Real.exp_add,two_mul,Real.exp_add,Real.exp_log hpos]; ring
    _ ≤ _ := by
      gcongr

private theorem norm_phaseWindow_shift (L X s : ℕ) (θ : ℝ) (f : ℕ → ℝ) :
    ‖phaseWindow L X θ (fun k => f (k+s))‖ = ‖phaseWindow (L+s) (X+s) θ f‖ := by
  have he : phaseWindow L X θ (fun k => f (k+s))*HyperbolaCorrelation.phase (θ*s) =
      phaseWindow (L+s) (X+s) θ f := by
    unfold phaseWindow
    rw [sum_mul]
    apply sum_bij (fun k _ => k+s)
    · intro k hk
      exact mem_Ioc.mpr (by have hh := mem_Ioc.mp hk; omega)
    · intro k _ k' _ he
      omega
    · intro k hk
      have hh := mem_Ioc.mp hk
      exact ⟨k-s,mem_Ioc.mpr (by omega),by omega⟩
    · intro k _
      simp only [Nat.cast_add,mul_add,HyperbolaCorrelation.phase_add,mul_assoc]
  simpa only [norm_mul,HyperbolaCorrelation.norm_phase,mul_one] using congrArg norm he

private theorem phaseWindow_sub_smul (L X : ℕ) (θ c : ℝ) (f g : ℕ → ℝ) :
    phaseWindow L X θ (fun k => f k-c*g k)=phaseWindow L X θ f-(c:ℂ)*phaseWindow L X θ g := by
  simp only [phaseWindow,Complex.ofReal_sub,Complex.ofReal_mul,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]

private theorem window_tripleLoss (l u z y : ℕ) (θ : ℝ) :
    phaseWindow l u θ (ChenSieve.tripleLoss z y) =
      (2:ℂ)⁻¹*phaseWindow l u θ (fun k => if ChenSieve.triple z y y k then 1 else 0)+
      phaseWindow l u θ (fun k => if ChenSieve.triple y u y k then 1 else 0) := by
  unfold phaseWindow
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have hiff : ChenSieve.triple y k y k ↔ ChenSieve.triple y u y k := by
    constructor
    · rintro ⟨a,b,c,ha,hb,hc,hl,hh,hab,hy,hbc,he⟩
      exact ⟨a,b,c,ha,hb,hc,hl,hh.trans (mem_Ioc.mp hk).2,hab,hy,hbc,he⟩
    · rintro ⟨a,b,c,ha,hb,hc,hl,_,hab,hy,hbc,he⟩
      have ha' := (Nat.le_mul_of_pos_right a hb.pos).trans (Nat.le_mul_of_pos_right (a*b) hc.pos)
      exact ⟨a,b,c,ha,hb,hc,hl,he ▸ ha',hab,hy,hbc,he⟩
  simp only [ChenSieve.tripleLoss,hiff]
  split_ifs <;> push_cast <;> ring

/-- The prime residual and the actual shifted three-prime loss, including both
original coefficients, measured against opposite translates of the same Cramér weight. -/
theorem shifted_minor_residuals (L X z y P : ℕ) (θ : ℝ) (a : ℤ) (q : ℕ) (Y A B : ℝ)
    (hq : 0<q) (hc : IsCoprime a (q:ℤ)) (ha : |θ-(a:ℝ)/q|≤1/(q:ℝ)^2)
    (hY : 1≤Y) (hl : Y≤q) (hr : (q:ℝ)≤L/Y) (hP : Y≤(P+1:ℕ)) (hz : Y≤(z+1:ℕ))
    (hzy : z≤y) (hL : 2≤L) (hPL : P≤L) (hLX : L<X) (hp : 2≤(L:ℝ)^(2/5:ℝ))
    (hlog : 1≤Real.log L) (hscale : Real.sqrt Y≤(X:ℝ)^(1/5:ℝ)) :
    let E := minorBudget (X+2) Y
    let v := |(RoughModel.primeSurvival P)⁻¹|
    ‖phaseWindow L X θ (fun k => (if k.Prime then 1 else 0)-A*cramer P k)‖ ≤ (1+3*|A| *v)*E ∧
    ‖phaseWindow L X θ (fun k => ChenSieve.tripleLoss z y (k+2)-B*cramer P (k+2))‖ ≤ (3+3*|B| *v)*E := by
  obtain ⟨hp',hc',_⟩ := joint_minor_inputs L X P θ a q Y hq hc ha hY hl hr hP hL hPL hLX hp hlog hscale
  have hL' : (L:ℝ)≤(L+2:ℕ) := by exact_mod_cast Nat.le_add_right L 2
  have hX' : (X:ℝ)≤(X+2:ℕ) := by exact_mod_cast Nat.le_add_right X 2
  have hY₀ := zero_lt_one.trans_le hY
  obtain ⟨_,hc₂,ht⟩ := joint_minor_inputs (L+2) (X+2) P θ a q Y hq hc ha hY hl
    (hr.trans (div_le_div_of_nonneg_right hL' hY₀.le)) hP (by omega) (by omega) (by omega)
    (hp.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hL' (by norm_num)))
    (hlog.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0<L)) hL'))
    (hscale.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hX' (by norm_num)))
  let v := |(RoughModel.primeSurvival P)⁻¹|
  let E := minorBudget (X+2) Y
  have he : minorBudget X Y≤E := minorBudget_mono (by omega) (by omega : X≤X+2) _
  have hcg {f g : ℕ → ℝ} {l u : ℕ} {b c d : ℝ}
      (hf : ‖phaseWindow l u θ f‖≤c*E) (hg : ‖phaseWindow l u θ g‖≤d*E) :
      ‖phaseWindow l u θ (fun k => f k-b*g k)‖ ≤ (c+|b| *d)*E := by
    rw [phaseWindow_sub_smul]
    apply (norm_sub_le ..).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ c*E+|b| *(d*E) := add_le_add hf (mul_le_mul_of_nonneg_left hg (abs_nonneg b))
      _ = _ := by ring
  dsimp only
  constructor
  · apply (hcg (b:=A) (by simpa only [one_mul] using hp'.trans he : ‖_‖≤1*E)
      (hc'.trans (mul_le_mul_of_nonneg_left he (by positivity)))).trans_eq
    ring
  · rw [norm_phaseWindow_shift (f:=fun k => ChenSieve.tripleLoss z y k-B*cramer P k) L X 2 θ]
    have h₁ := ht z y y hz
    have h₂ := ht y (X+2) y (hz.trans (by exact_mod_cast Nat.succ_le_succ hzy))
    have htr : ‖phaseWindow (L+2) (X+2) θ (ChenSieve.tripleLoss z y)‖≤3*E := by
      rw [window_tripleLoss]
      apply (norm_add_le ..).trans
      rw [norm_mul]
      rw [norm_inv,Complex.norm_ofNat]
      dsimp only [E]
      linarith only [h₁,h₂]
    exact (hcg htr hc₂).trans_eq (by dsimp only [v,E]; ring)


/-- Complement of the rational neighborhoods of height H.  Unreduced
fractions add no points to the neighborhoods of the reduced fractions. -/
def outsideRationals (L H : ℕ) (θ : ℝ) : Prop :=
  ∀ a : ℤ, ∀ q : ℕ, 0<q → q<H → (H:ℝ)/((q:ℝ)*L) < |θ-(a:ℝ)/q|

private theorem translated_approximant {L D Y d : ℕ} (θ : ℝ) (j : ℕ) (hd : 0<d)
    (hdD : d≤D) (hY : 0<Y) (hYL : Y≤L) (hout : outsideRationals L (D*Y) θ) :
    ∃ (a : ℤ) (q : ℕ), 0<q ∧ IsCoprime a (q:ℤ) ∧
      |θ+(j:ℝ)/d-(a:ℝ)/q|≤1/(q:ℝ)^2 ∧ Y≤q ∧ (q:ℝ)≤L/Y := by
  let T := L/Y
  obtain ⟨v,hv,ht⟩ := Real.exists_rat_abs_sub_le_and_den_le (θ+(j:ℝ)/d) (Nat.div_pos hYL hY)
  rw [Rat.cast_def] at hv
  have hvd : (0:ℝ)<v.den := Nat.cast_pos.mpr v.pos
  have hd' : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have hY' : (0:ℝ)<Y := Nat.cast_pos.mpr hY
  have hL' : (0:ℝ)<L := Nat.cast_pos.mpr (hY.trans_le hYL)
  have hfrac : 1/(((T:ℝ)+1)*v.den) ≤ (Y:ℝ)/((v.den:ℝ)*L) := by
    have he : (L:ℝ)≤Y*((T:ℝ)+1) := by exact_mod_cast (Nat.lt_mul_div_succ L hY).le
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left he hvd.le]
  have hc : IsCoprime v.num (v.den:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using v.reduced)
  have hden : Y≤v.den := by
    by_contra! hs
    have hlt : d*v.den<D*Y := (Nat.mul_lt_mul_of_pos_left hs hd).trans_le (Nat.mul_le_mul_right Y hdD)
    have h := hout (v.num*(d:ℤ)-(j:ℤ)*v.den) (d*v.den) (Nat.mul_pos hd v.pos) hlt
    have he : θ+(j:ℝ)/d-(v.num:ℝ)/v.den = θ-((v.num*(d:ℤ)-(j:ℤ)*v.den:ℤ):ℝ)/(d*v.den:ℕ) := by
      push_cast
      field_simp
      ring
    rw [←he] at h
    apply (not_lt_of_ge ((hv.trans hfrac).trans ?_)) h
    push_cast
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h' : (d:ℝ)≤D := by exact_mod_cast hdD
    nlinarith only [mul_le_mul_of_nonneg_right h' (mul_nonneg (mul_nonneg hY'.le hvd.le) hL'.le)]
  refine ⟨v.num,v.den,v.pos,hc,hv.trans ?_,hden,(by exact_mod_cast ht : (v.den:ℝ)≤T).trans Nat.cast_div_le⟩
  apply one_div_le_one_div_of_le (by positivity)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ_of_le ht) hvd.le

private theorem window_residue_bound {L X d : ℕ} [NeZero d] (s : ℕ) (θ : ℝ) (f : ℕ → ℝ)
    {B : ℝ} (h : ∀ j : ZMod d, ‖phaseWindow L X (θ+j.val/d) f‖≤B) :
    ‖phaseWindow L X θ (fun k => if d∣k+s then f k else 0)‖≤B := by
  let g := fun k : ℕ => if L<k then (f k:ℂ) else 0
  have interval (F : ℕ → ℂ) : (∑ k ∈ range (X+1), if L<k then F k else 0) =
      ∑ k ∈ Ioc L X, F k := by
    rw [←sum_filter]
    congr 1
    ext k
    simp only [mem_filter,mem_range,mem_Ioc]
    omega
  have he (t : ℝ) : PrimeFourier.exponentialSum X g t=phaseWindow L X t f := by
    rw [PrimeFourier.exponentialSum,phaseWindow,←interval]
    apply sum_congr rfl
    intro k _
    by_cases hk : L<k <;> simp [g,hk,HyperbolaCorrelation.phase_eq_vaughan,mul_comm t (k:ℝ)]
  have hb := PrimeFourier.residue_bound s (N:=X) (d:=d) (t:=θ) g (fun j => he _ ▸ h j)
  apply le_trans (le_of_eq (congrArg norm ?_)) hb
  rw [phaseWindow,←interval]
  apply sum_congr rfl
  intro k _
  by_cases hk : L<k <;> by_cases hd : d∣k+s <;>
    simp [g,hk,hd,HyperbolaCorrelation.phase_eq_vaughan,mul_comm θ (k:ℝ)]

/-- Multiplication by a shifted pre-sieve of level D costs its coefficient
mass. All translates lie on admissible minor arcs outside one enlarged set. -/
private theorem divisor_window_bound {L X D Y : ℕ} (s : ℕ) (θ : ℝ) (w f : ℕ → ℝ)
    {B : ℝ} (hY : 0<Y) (hYL : Y≤L) (hout : outsideRationals L (D*Y) θ)
    (h : ∀ (t : ℝ) (a : ℤ) (q : ℕ), 0<q → IsCoprime a (q:ℤ) →
      |t-(a:ℝ)/q|≤1/(q:ℝ)^2 → Y≤q → (q:ℝ)≤L/Y → ‖phaseWindow L X t f‖≤B) :
    ‖phaseWindow L X θ (fun k => CommonModel.progressionWeight (Icc 1 D) w (k+s)*f k)‖ ≤
      (∑ d ∈ Icc 1 D, |w d|)*B := by
  have he : phaseWindow L X θ (fun k => CommonModel.progressionWeight (Icc 1 D) w (k+s)*f k) =
      ∑ d ∈ Icc 1 D, (w d:ℂ)*phaseWindow L X θ (fun k => if d∣k+s then f k else 0) := by
    simp only [phaseWindow,CommonModel.progressionWeight,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro k _
    by_cases hd : d∣k+s <;> simp [hd,mul_assoc]
  rw [he,sum_mul]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro d hd
  obtain ⟨hd₀,hdD⟩ := mem_Icc.mp hd
  letI : NeZero d := ⟨Nat.ne_of_gt hd₀⟩
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply window_residue_bound
  intro j
  obtain ⟨a,q,hq,hc,ha,hl,hr⟩ := translated_approximant θ j.val hd₀ hdD hY hYL hout
  exact h _ a q hq hc ha hl hr

/-- Both shifted pre-sieves are retained when replacing the two arithmetic
inputs. Their signed difference is estimated on the entire complement of the
rational neighborhoods, with no restriction on the test's Fourier support. -/
theorem presieved_minor_residual (L X D Y z y P : ℕ) (θ A B : ℝ) (w₁ w₂ : ℕ → ℝ)
    (hY : 1≤Y) (hYL : Y≤L) (hP : Y≤P+1) (hz : Y≤z+1) (hzy : z≤y) (hL : 2≤L)
    (hPL : P≤L) (hLX : L<X) (hp : 2≤(L:ℝ)^(2/5:ℝ)) (hlog : 1≤Real.log L)
    (hscale : Real.sqrt Y≤(X:ℝ)^(1/5:ℝ)) (hout : outsideRationals L (D*Y) θ) :
    let f := fun k => CommonModel.progressionWeight (Icc 1 D) w₁ (k+2)*
      ((if k.Prime then 1 else 0)-A*cramer P k)
    let g := fun k => CommonModel.progressionWeight (Icc 1 D) w₂ k*
      (ChenSieve.tripleLoss z y (k+2)-B*cramer P (k+2))
    let v := |(RoughModel.primeSurvival P)⁻¹|
    ‖phaseWindow L X θ (fun k => f k-g k)‖ ≤
      ((∑ d ∈ Icc 1 D, |w₁ d|)*(1+3*|A| *v)+(∑ d ∈ Icc 1 D, |w₂ d|)*(3+3*|B| *v))*minorBudget (X+2) Y := by
  intro f g v
  have hb (t : ℝ) (a : ℤ) (q : ℕ) (hq : 0<q) (hc : IsCoprime a (q:ℤ))
      (ha : |t-(a:ℝ)/q|≤1/(q:ℝ)^2) (hl : Y≤q) (hr : (q:ℝ)≤L/Y) :=
    shifted_minor_residuals L X z y P t a q Y A B hq hc ha (by exact_mod_cast hY)
      (by exact_mod_cast hl) hr (by exact_mod_cast hP) (by exact_mod_cast hz) hzy hL hPL hLX hp hlog hscale
  have h₁ := divisor_window_bound (X:=X) 2 θ w₁ _ hY hYL hout (fun t a q hq hc ha hl hr => (hb t a q hq hc ha hl hr).1)
  have h₂ := divisor_window_bound (X:=X) 0 θ w₂ _ hY hYL hout (fun t a q hq hc ha hl hr => (hb t a q hq hc ha hl hr).2)
  have he : phaseWindow L X θ (fun k => f k-g k)=phaseWindow L X θ f-phaseWindow L X θ g := by
    simpa only [one_mul,Complex.ofReal_one] using phaseWindow_sub_smul L X θ 1 f g
  rw [he]
  apply (norm_sub_le ..).trans
  exact (add_le_add h₁ (by simpa only [Nat.add_zero] using h₂ : ‖phaseWindow L X θ g‖≤_)).trans_eq (by ring)

def presieveResidual (D z y P : ℕ) (A B : ℝ) (w₁ w₂ : ℕ → ℝ) (k : ℕ) : ℝ :=
  CommonModel.progressionWeight (Icc 1 D) w₁ (k+2)*((if k.Prime then 1 else 0)-A*cramer P k) -
  CommonModel.progressionWeight (Icc 1 D) w₂ k*(ChenSieve.tripleLoss z y (k+2)-B*cramer P (k+2))

private theorem minorBudget_at_dyadic {X : ℕ} (hX : 2≤X) (hl : 1≤Real.log (X+2:ℕ)) (Y : ℕ) :
    minorBudget (X+2) Y ≤ (2*100000*5^4)*(Real.log (X+2:ℕ))^4*((X:ℝ)/Real.sqrt Y) := by
  let n := X+2
  let l := Real.log (n:ℝ)
  have hlog := CommonModel.log_two_count hl
  have hn : 0<(n:ℝ) := by dsimp [n]; positivity
  have hlog' : Real.log (2*(n:ℝ)) ≤ 2*l := by
    rw [Real.log_mul (by norm_num) hn.ne']
    dsimp only [l]; linarith only [Real.log_two_lt_d9,hl]
  have hm : minorLog n≤5*l := by dsimp only [minorLog,n,l] at *; linarith only [hlog,hlog',hl]
  have hm₀ : 0≤ minorLog n := zero_le_one.trans (minor_log_bounds (by dsimp [n]; omega : 0<n) le_rfl
    (by dsimp [n]; omega : 0<n) le_rfl).1
  have hnX : (n:ℝ)≤2*X := by exact_mod_cast (show X+2≤2*X by omega)
  calc
    _ ≤ 100000*(5*l)^4*((2*X)/Real.sqrt Y) := by
      change 100000*(minorLog n)^4*((n:ℝ)/Real.sqrt Y)≤_
      gcongr
    _ = _ := by dsimp only [l,n]; ring

private theorem presieved_minor_power (γ : ℝ) (hγ : 0<γ) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (D Y z y P : ℕ) (θ A B : ℝ) (w₁ w₂ : ℕ → ℝ),
      let L := X/2
      let l := Real.log (X+2:ℕ)
      let W := l^k
      (X:ℝ)^γ≤Y → (D:ℝ)≤(X:ℝ)^(γ/16) → Y≤L → Y≤P+1 → Y≤z+1 → z≤y → 2≤P → P≤L →
      Real.sqrt Y≤(X:ℝ)^(1/5:ℝ) → |A|≤W → |B|≤W →
      (∀ d ∈ Icc 1 D, |w₁ d|≤W ∧ |w₂ d|≤W) →
      outsideRationals L (D*Y) θ →
      ‖phaseWindow L X θ (presieveResidual D z y P A B w₁ w₂)‖≤(X:ℝ)^(1-3*γ/8) := by
  obtain ⟨C,hC,hc⟩ := cramer_normalization_bound
  let K : ℝ := (4+6*C)*(2*100000*5^4)
  let j := 2*k+6
  have hcst : 0<K*2^j := by dsimp only [K]; positivity
  have hLtop : Tendsto (fun X : ℕ => X/2) atTop atTop :=
    tendsto_atTop.mpr (fun n => (eventually_ge_atTop (2*n)).mono fun X hX => by omega)
  have hcast := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hLtop
  filter_upwards [eventually_ge_atTop (4:ℕ),
    (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).comp hcast).eventually_ge_atTop 2,
    CommonModel.logs_below_power j hcst (by positivity : 0<γ/16)] with X hX hlog hp hpoly
  let L := X/2
  let l := Real.log (X+2:ℕ)
  let W := l^k
  have hLl : (L:ℝ)≤(X+2:ℕ) := by exact_mod_cast (show L≤X+2 by dsimp [L]; omega)
  have hL : 2≤L := by dsimp [L]; omega
  have hLX : L<X := by dsimp [L]; omega
  have hl : 1≤l := hlog.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0<L)) hLl)
  have hW : 1≤W := one_le_pow₀ hl
  have hl₂ := one_le_pow₀ hl (n:=2)
  have hX₀ : (0:ℝ)<X := Nat.cast_pos.mpr (by omega)
  have hX₁ : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have hln : l≤2*Real.log X :=
    (Real.log_le_log (by exact_mod_cast (show 0<X+2 by omega) : (0:ℝ)<(X+2:ℕ))
      (by exact_mod_cast (show X+2≤X^2 by nlinarith [Nat.mul_le_mul_right X hX]) : ((X+2:ℕ):ℝ)≤(X:ℝ)^2)).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have hp' : K*l^j≤(X:ℝ)^(γ/16) := calc
    K*l^j ≤ K*(2*Real.log X)^j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hl) hln j)
      (by dsimp [K]; positivity)
    _ ≤ _ := by rw [mul_pow,←mul_assoc]; exact hpoly
  dsimp only
  intro D Y z y P θ A B w₁ w₂ hY hD hYL hP hz hzy hP₂ hPL hscale hA hB hw hout
  have hY₁ : 1≤Y := by
    exact_mod_cast (Real.one_le_rpow hX₁ hγ.le).trans hY
  have hw₁ (w : ℕ → ℝ) (h : ∀ d ∈ Icc 1 D, |w d|≤W) : (∑ d ∈ Icc 1 D, |w d|) ≤ (D:ℝ)*W := calc
    _ ≤ ∑ _d ∈ Icc 1 D, W := sum_le_sum h
    _ = _ := by simp [Nat.card_Icc]
  let v := |(RoughModel.primeSurvival P)⁻¹|
  have hv : v≤C*l^2 := hc P (X+2) hP₂ (by omega)
  have hWl : 1≤W*l^2 := one_le_mul_of_one_le_of_one_le hW hl₂
  have hf₁ : 1+3*|A| *v≤(1+3*C)*(W*l^2) := by
    nlinarith only [mul_le_mul hA hv (abs_nonneg _) (zero_le_one.trans hW),hWl]
  have hf₂ : 3+3*|B| *v≤(3+3*C)*(W*l^2) := by
    nlinarith only [mul_le_mul hB hv (abs_nonneg _) (zero_le_one.trans hW),hWl]
  have hmass : (∑ d ∈ Icc 1 D, |w₁ d|)*(1+3*|A| *v)+(∑ d ∈ Icc 1 D, |w₂ d|)*(3+3*|B| *v)
      ≤ (4+6*C)*D*W^2*l^2 := by
    have h₁ := mul_le_mul (hw₁ _ (fun d hd => (hw d hd).1)) hf₁ (by dsimp [v]; positivity) (by positivity)
    have h₂ := mul_le_mul (hw₁ _ (fun d hd => (hw d hd).2)) hf₂ (by dsimp [v]; positivity) (by positivity)
    linarith only [add_le_add h₁ h₂]
  have hden : (X:ℝ)^(γ/2)≤Real.sqrt Y := by
    rw [Real.sqrt_eq_rpow,show γ/2=γ*(1/2) by ring,Real.rpow_mul hX₀.le]
    exact Real.rpow_le_rpow (by positivity) hY (by norm_num)
  have hn := presieved_minor_residual L X D Y z y P θ A B w₁ w₂ hY₁ hYL hP hz hzy hL hPL hLX hp hlog hscale hout
  apply hn.trans
  calc
    _ ≤ ((4+6*C)*D*W^2*l^2)*((2*100000*5^4)*l^4*((X:ℝ)/Real.sqrt Y)) := by
      apply mul_le_mul hmass (minorBudget_at_dyadic (by omega) hl Y) _ (by positivity)
      dsimp only [minorBudget]; positivity
    _ = (D:ℝ)*(K*l^j)*((X:ℝ)/Real.sqrt Y) := by dsimp only [K,W,j]; rw [show (2:ℕ)*k=k*2 by omega,pow_add,pow_mul]; ring
    _ ≤ (X:ℝ)^(γ/16)*(X:ℝ)^(γ/16)*((X:ℝ)/((X:ℝ)^(γ/2))) := by
      apply mul_le_mul (mul_le_mul hD hp' (by dsimp [K]; positivity) (by positivity))
        (div_le_div_of_nonneg_left hX₀.le (by positivity) hden) (by positivity) (by positivity)
    _ = _ := by
      rw [←Real.rpow_add hX₀,←mul_div_assoc,←Real.rpow_add_one hX₀.ne',←Real.rpow_sub hX₀]
      congr 1
      ring


/-- The combined pre-sieved replacement error on the complement of all
rationals of height DY fits the masked model margin, simultaneously for each
test outside its own power-saving set of ordinary integer targets. -/
theorem presieved_minor_model_margin (ρ γ : ℝ) (hρ : 0<ρ) (hγ : 0<γ) (k : ℕ) :
    ∃ U₀ : ℕ, 0<U₀ ∧ ∀ U : ℕ, U₀≤U → ∀ᶠ X : ℕ in atTop,
      let L := X/2
      let l := Real.log (X+2:ℕ)
      let model := fun v => (ρ/l^2)*RoughModel.modelWeight X (FareyBrun.cut X U) v
      ∀ (D Y z y P : ℕ) (A B : ℝ) (w₁ w₂ : ℕ → ℝ),
        (X:ℝ)^γ≤Y → (D:ℝ)≤(X:ℝ)^(γ/16) → Y≤L → Y≤P+1 → Y≤z+1 → z≤y → 2≤P → P≤L →
        Real.sqrt Y≤(X:ℝ)^(1/5:ℝ) → |A|≤l^k → |B|≤l^k →
        (∀ d ∈ Icc 1 D, |w₁ d|≤l^k ∧ |w₂ d|≤l^k) →
        ∀ (m : ℕ) [NeZero m], 2*X< m → ∀ h : ZMod m → ℂ, (∑ v : ZMod m, ‖h v‖^2)≤(X:ℝ)^(1+γ/16) →
        let S := (univ : Finset (ZMod m)).filter (fun b => outsideRationals L (D*Y) ((b.val:ℝ)/m))
        let F := fun b : ZMod m => phaseWindow L X ((b.val:ℝ)/m) (presieveResidual D z y P A B w₁ w₂)
        ∃ E : Finset ℕ, (E.card:ℝ)≤(X:ℝ)^(1-γ/2) ∧ ∀ n : ℕ, 5*X≤4*n → 4*n≤7*X →
          Nat.mod n 6=4 → Compatible n → n∉E →
          4*‖PrimeFourier.band S F h n‖≤convolution (restrictCubes 7 model) (restrictCubes 13 model) n := by
  obtain ⟨U₀,hU₀,c,hc,hmargin⟩ := ChenSieve.raw_model_square_margin ρ hρ k
  refine ⟨U₀,hU₀,?_⟩
  intro U hU
  have hscale := CommonModel.logs_below_power 4 (by positivity : 0<16/c) (by positivity : 0<γ/16)
  filter_upwards [presieved_minor_power γ hγ k,hmargin U hU,hscale,eventually_ge_atTop (4:ℕ)] with X hbound hm hlogs hX
  let l := Real.log (X+2:ℕ)
  have hX₀ : 0<(X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hX₁ : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have hl : 0<l := Real.log_pos (by exact_mod_cast (show 1<X+2 by omega))
  have hln : l≤2*Real.log X :=
    (Real.log_le_log (by exact_mod_cast (show 0<X+2 by omega) : (0:ℝ)<(X+2:ℕ))
      (by exact_mod_cast (show X+2≤X^2 by nlinarith [Nat.mul_le_mul_right X hX]) : ((X+2:ℕ):ℝ)≤(X:ℝ)^2)).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have hfloor : (X:ℝ)^(1-γ/16)≤c*X/l^4 := by
    have ht : l^4 ≤ c*((X:ℝ)^(γ/16)) := by
      have hg := mul_le_mul_of_nonneg_left hlogs hc.le
      have he : c*(16/c*(Real.log X)^4)=16*(Real.log X)^4 := by field_simp
      rw [he] at hg
      exact (pow_le_pow_left₀ hl.le hln 4).trans (by norm_num [mul_pow]; exact hg)
    apply (le_div_iff₀ (pow_pos hl 4)).mpr
    calc
      _ ≤ (X:ℝ)^(1-γ/16)*(c*(X:ℝ)^(γ/16)) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = c*X := by rw [mul_left_comm,←Real.rpow_add hX₀,sub_add_cancel,Real.rpow_one]
  dsimp only
  intro D Y z y P A B w₁ w₂ hY hD hYL hP hz hzy hP₂ hPL hs hA hB hw m _ hmX h hh
  let S := (univ : Finset (ZMod m)).filter (fun b => outsideRationals (X/2) (D*Y) ((b.val:ℝ)/m))
  let F := fun b : ZMod m => phaseWindow (X/2) X ((b.val:ℝ)/m) (presieveResidual D z y P A B w₁ w₂)
  let G := PrimeFourier.band S F h
  let t := (X:ℝ)^(1-γ/16)
  let V := (univ : Finset (ZMod m)).filter (fun n => t<‖G n‖)
  have hF (b : ZMod m) (hb : b∈S) : ‖F b‖≤(X:ℝ)^(1-3*γ/8) :=
    hbound D Y z y P _ A B w₁ w₂ hY hD hYL hP hz hzy hP₂ hPL hs hA hB hw (mem_filter.mp hb).2
  have henergy := (PrimeFourier.band_energy S F h hF).trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  have ht : 0<t := Real.rpow_pos_of_pos hX₀ _
  have hcard : (V.card:ℝ)*t^2 ≤ ∑ n : ZMod m, ‖G n‖^2 := calc
    _ = ∑ _n ∈ V, t^2 := by simp
    _ ≤ ∑ n ∈ V, ‖G n‖^2 := sum_le_sum (fun n hn => pow_le_pow_left₀ ht.le (mem_filter.mp hn).2.le 2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hV : (V.card:ℝ)≤(X:ℝ)^(1-γ/2) := by
    apply le_of_mul_le_mul_right (a:=t^2) _ (sq_pos_of_pos ht)
    apply (hcard.trans henergy).trans
    dsimp only [t]
    rw [←Real.rpow_mul_natCast hX₀.le,←Real.rpow_mul_natCast hX₀.le,←Real.rpow_add hX₀,←Real.rpow_add hX₀]
    apply Real.rpow_le_rpow_of_exponent_le hX₁
    push_cast
    linarith only [hγ]
  refine ⟨V.image ZMod.val,(by exact_mod_cast card_image_le (s:=V) (f:=ZMod.val) :
    ((V.image ZMod.val).card:ℝ)≤V.card).trans hV,?_⟩
  intro n hn₁ hn₂ hn₆ hc' hn
  have hn' : n< m := by omega
  have he : ¬(n:ZMod m)∈V := by
    intro hnV
    apply hn
    exact mem_image.mpr ⟨(n:ZMod m),hnV,ZMod.val_natCast_of_lt hn'⟩
  have hg : ‖G (n:ZMod m)‖≤t := le_of_not_gt (fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact (mul_le_mul_of_nonneg_left (hg.trans hfloor) (by norm_num : (0:ℝ)≤4)).trans (hm n hn₁ hn₂ hn₆ hc').1

end SwitchedArcs

namespace ModelDescent

open Finset OAI.Problem337

/-- Fourier coefficient of one arithmetic progression at a reduced rational. -/
def classCoefficient (a : ℤ) (q t r : ℕ) : ℂ :=
  if q ∣ t then RealPhase.phase ((a:ℝ)/q*r)/(t:ℂ) else 0

private theorem phase_congr {q k r : ℕ} (hq : 0<q) (a : ℤ) (h : Nat.ModEq q k r) :
    RealPhase.phase ((a:ℝ)/q*k)=RealPhase.phase ((a:ℝ)/q*r) := by
  obtain ⟨j,hj⟩ := Nat.modEq_iff_dvd.mp h
  have hr : (r:ℝ)-(k:ℝ)=(q:ℝ)*(j:ℝ) := by exact_mod_cast hj
  have hq' : (q:ℝ)≠0 := (Nat.cast_pos.mpr hq).ne'
  have he : (a:ℝ)/q*r=(a:ℝ)/q*k+((a*j:ℤ):ℝ) := by
    push_cast
    field_simp
    nlinarith only [congrArg (fun x : ℝ => (a:ℝ)*x) hr]
  rw [he, RealPhase.phase_add]
  have hi : RealPhase.phase ((a*j:ℤ):ℝ)=1 := by
    simpa only [RealPhase.phase,VaughanBilinear.phase_eq_geometric_phase] using VaughanBilinear.phase_int (a*j)
  rw [hi,mul_one]

private theorem rational_distance {a : ℤ} {q t : ℕ} (hq : 0<q) (hc : IsCoprime a (q:ℤ))
    (h : ¬q∣t) : 1/(q:ℝ)≤RealPhase.integerDistance ((a:ℝ)/q*t) := by
  let j : ℤ := round ((a:ℝ)/q*t)
  have hn : a*(t:ℤ)-(q:ℤ)*j ≠ 0 := by
    intro he
    have hh : (q:ℤ) ∣ a*(t:ℤ) := ⟨j,sub_eq_zero.mp he⟩
    exact h (by exact_mod_cast hc.symm.dvd_of_dvd_mul_left hh)
  have hl : (1:ℝ)≤|((a*(t:ℤ)-(q:ℤ)*j:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hq' : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have he : (a:ℝ)/q*t-j=((a*(t:ℤ)-(q:ℤ)*j:ℤ):ℝ)/q := by push_cast; field_simp
  change 1/(q:ℝ)≤|(a:ℝ)/q*t-(j:ℝ)|
  rw [he,abs_div,abs_of_pos hq']
  exact div_le_div_of_nonneg_right hl hq'.le

private theorem class_param {T t r : ℕ} (ht : 0<t) (hr : r<t) (hT : r≤T) :
    ((range (T+1)).filter (fun k => Nat.ModEq t k r)) =
      (range ((T-r)/t+1)).image (fun v => r+t*v) := by
  ext k
  constructor
  · intro hk
    obtain ⟨hkT,hkr⟩ := mem_filter.mp hk
    have hm : Nat.mod k t=r := (show Nat.mod k t=Nat.mod r t from hkr).trans (Nat.mod_eq_of_lt hr)
    have he : r+t*(k/t)=k := by rw [←hm]; exact Nat.mod_add_div k t
    have hkt := mem_range.mp hkT
    exact mem_image.mpr ⟨k/t,mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ht).mpr
      (by rw [mul_comm]; omega))),he⟩
  · intro hk
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
    have hh := (Nat.le_div_iff_mul_le ht).mp (Nat.le_of_lt_succ (mem_range.mp hv))
    rw [mul_comm v t] at hh
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.add_mul_mod_self_left r t v⟩

private def classRow (t r k : ℕ) : ℂ := if Nat.ModEq t k r then 1 else 0

/-- On each initial interval the progression differs from its rational main term by at most q. -/
private theorem class_prefix (a : ℤ) (q t r T : ℕ) (hq : 0<q) (ht : 0<t)
    (hc : IsCoprime a (q:ℤ)) :
    ‖∑ k ∈ range (T+1), (RealPhase.phase ((a:ℝ)/q*k)*classRow t r k-
      classCoefficient a q t r)‖ ≤ q := by
  let A := (range (T+1)).filter (fun k => Nat.ModEq t k r)
  have he : (∑ k ∈ range (T+1), RealPhase.phase ((a:ℝ)/q*k)*classRow t r k) =
      ∑ k ∈ A, RealPhase.phase ((a:ℝ)/q*k) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro k _
    by_cases h : Nat.ModEq t k r <;> simp [classRow,h]
  rw [sum_sub_distrib,he]
  by_cases hd : q∣t
  · have hconst (k : ℕ) (hk : k∈A) := phase_congr hq a (((mem_filter.mp hk).2).of_dvd hd)
    have hcnt := Conjectures.Goldbach.FareyFullSieveRemainder_aux.card_modEq_Icc t r 0 T ht (Nat.zero_le _)
    have hI : Icc 0 T=range (T+1) := by ext k; simp
    rw [hI] at hcnt
    have hmain : (∑ k ∈ A, RealPhase.phase ((a:ℝ)/q*k))=
        (A.card:ℂ)*RealPhase.phase ((a:ℝ)/q*r) := by
      rw [sum_congr rfl hconst,sum_const,nsmul_eq_mul]
    rw [hmain]
    simp only [classCoefficient,ite_eq_left hd,sum_const,card_range,nsmul_eq_mul]
    have hfac : (A.card:ℂ)*RealPhase.phase ((a:ℝ)/q*r)-((T+1:ℕ):ℂ)*(RealPhase.phase ((a:ℝ)/q*r)/t) =
        (((A.card:ℝ)-((T+1:ℕ):ℝ)/t:ℝ):ℂ)*RealPhase.phase ((a:ℝ)/q*r) := by push_cast; ring
    rw [hfac,norm_mul,RealPhase.norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact (by simpa [A] using hcnt : |(A.card:ℝ)-((T+1:ℕ):ℝ)/t|≤1).trans (by exact_mod_cast hq)
  · simp only [classCoefficient,ite_eq_right hd,sum_const_zero,sub_zero]
    let r₀ := Nat.mod r t
    have hr₀ : r₀<t := Nat.mod_lt _ ht
    have hr : Nat.ModEq t r r₀ := Nat.mod_modEq .. |>.symm
    have hA : A = (range (T+1)).filter (fun k => Nat.ModEq t k r₀) :=
      filter_congr (fun _ _ => ⟨fun h => h.trans hr,fun h => h.trans hr.symm⟩)
    by_cases hT : r₀≤T
    · rw [hA,class_param ht hr₀ hT,sum_image (fun x _ y _ heq =>
          Nat.eq_of_mul_eq_mul_left ht (Nat.add_left_cancel heq))]
      let x := (a:ℝ)/q*t
      have hgeom := RealPhase.norm_sum_shift_phase_le_envelope x ((a:ℝ)/q*r₀) 0 ((T-r₀)/t+1)
      have hx (v : ℕ) : (a:ℝ)/q*(r₀+t*v:ℕ)=x*(0+(v:ℝ))+(a:ℝ)/q*r₀ := by dsimp [x]; push_cast; ring
      simp_rw [hx]
      apply hgeom.trans
      have hl := rational_distance hq hc hd
      have hp : 0<RealPhase.integerDistance x := lt_of_lt_of_le (by positivity : 0<1/(q:ℝ)) hl
      rw [RealPhase.envelope,ite_eq_right hp.ne']
      apply (min_le_right ..).trans
      apply (div_le_iff₀ (by positivity)).mpr
      have h1 := (div_le_iff₀ (by exact_mod_cast hq : (0:ℝ)<q)).mp hl
      nlinarith only [h1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) hp.le]
    · have hem : A=∅ := eq_empty_iff_forall_notMem.mpr (by
        intro k hk
        obtain ⟨hkT,hkr⟩ := mem_filter.mp hk
        have hl := Nat.mod_le k t
        change Nat.mod k t=r₀ at hkr
        have hh : r₀≤k := hkr ▸ hl
        have hklt : k<T+1 := mem_range.mp hkT
        omega)
      simp [hem]

/-- The intermediate divisor condition, centered at its density inside a coprime class. -/
def centeredRow (s d r b k : ℕ) : ℝ :=
  (if Nat.ModEq s k r then 1 else 0)*((if Nat.ModEq d k b then 1 else 0)-1/(d:ℝ))

private def centeredCoefficient (a : ℤ) (q s d r b : ℕ) : ℂ :=
  classCoefficient a q (s*d) (CommonModel.crtClass s d r b)-classCoefficient a q s r/d

private theorem centered_prefix (a : ℤ) (q s d r b T : ℕ) (hq : 0<q) (hs : 0<s) (hd : 0<d)
    (hc : IsCoprime a (q:ℤ)) (h : s.Coprime d) :
    ‖∑ k ∈ range (T+1), (RealPhase.phase ((a:ℝ)/q*k)*(centeredRow s d r b k:ℂ)-
      centeredCoefficient a q s d r b)‖≤2*q := by
  let c := CommonModel.crtClass s d r b
  let e := fun k : ℕ => RealPhase.phase ((a:ℝ)/q*k)
  let v := fun t u k : ℕ => e k*classRow t u k-classCoefficient a q t u
  have hrow (k : ℕ) : (centeredRow s d r b k:ℂ)=classRow (s*d) c k-classRow s r k/d := by
    have hh := CommonModel.single_class (a:=r) (b:=b) (k:=k) h
    dsimp only [centeredRow,classRow,c]
    by_cases h₁ : Nat.ModEq s k r <;> by_cases h₂ : Nat.ModEq d k b <;> simp [←hh,h₁,h₂]
  have he (k : ℕ) : e k*(centeredRow s d r b k:ℂ)-centeredCoefficient a q s d r b=
      v (s*d) c k-v s r k/d := by
    rw [hrow]
    dsimp [v,centeredCoefficient,c]
    ring
  change ‖∑ k ∈ range (T+1), (e k*(centeredRow s d r b k:ℂ)-centeredCoefficient a q s d r b)‖≤_
  simp_rw [he]
  rw [sum_sub_distrib,←sum_div]
  apply (norm_sub_le ..).trans
  rw [norm_div,Complex.norm_natCast]
  have h₁ := class_prefix a q (s*d) c T hq (Nat.mul_pos hs hd) hc
  have h₂ := div_le_div_of_nonneg_right (class_prefix a q s r T hq hs hc) (Nat.cast_nonneg (α:=ℝ) d)
  exact (add_le_add h₁ (h₂.trans (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd)))).trans_eq (by ring)

private theorem coefficient_cancels {a : ℤ} {q s d r b : ℕ} (hq : 0<q) (h : s.Coprime d)
    (hzero : q∣s ∨ ¬q∣s*d) : centeredCoefficient a q s d r b=0 := by
  rcases hzero with hs | hsd
  · have hsd := hs.trans (dvd_mul_right s d)
    have he := phase_congr hq a (((CommonModel.crt_residues (a:=r) (b:=b) h).1).of_dvd hs)
    simp only [centeredCoefficient,classCoefficient,ite_eq_left hs,ite_eq_left hsd,he,Nat.cast_mul]
    ring
  · have hs : ¬q∣s := fun hi => hsd (hi.trans (dvd_mul_right s d))
    simp [centeredCoefficient,classCoefficient,hs,hsd]

private theorem centeredCoefficient_bound {a : ℤ} {q s d r b p : ℕ} (hq : 0<q)
    (h : s.Coprime d) (hp : p.Prime) (hpq : p∣q) (hps : ¬p∣s) :
    ‖centeredCoefficient a q s d r b‖≤
      if p∣d then 1/((s:ℝ)*d) else 0 := by
  have hs : ¬q∣s := fun hh => hps (hpq.trans hh)
  by_cases hsd : q∣s*d
  · have hd : p∣d := (hp.dvd_mul.mp (hpq.trans hsd)).resolve_left hps
    simp [centeredCoefficient,classCoefficient,hsd,hs,hd,RealPhase.norm_phase]
  · rw [coefficient_cancels hq h (Or.inr hsd),norm_zero]
    split <;> positivity

private theorem harmonic_multiples (D p : ℕ) (hp : 0<p) (V : Finset ℕ) (hV : V⊆Icc 1 D) :
    ∑ d ∈ V, (if p∣d then 1/(d:ℝ) else 0) ≤ (harmonic D:ℝ)/p := by
  let A := V.filter (fun d => p∣d)
  have hA : A.image (·/p) ⊆ Icc 1 D := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨hdV,hm⟩ := mem_filter.mp hd
    have hI := mem_Icc.mp (hV hdV)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hI.1 hm) hp,(Nat.div_le_self ..).trans hI.2⟩
  have hinj : Set.InjOn (fun d : ℕ => d/p) (A: Set ℕ) := by
    intro x hx y hy he
    simpa only [Nat.div_mul_cancel (mem_filter.mp hx).2,Nat.div_mul_cancel (mem_filter.mp hy).2]
      using congrArg (fun k => k*p) he
  rw [←sum_filter]
  change (∑ d ∈ A, 1/(d:ℝ))≤_
  calc
    _ = (∑ k ∈ A.image (·/p), 1/(k:ℝ))/p := by
      rw [sum_image hinj,Finset.sum_div]
      apply sum_congr rfl
      intro d hd
      have he := Nat.div_mul_cancel (mem_filter.mp hd).2
      rw [div_div,←Nat.cast_mul,he]
    _ ≤ (∑ k ∈ Icc 1 D, 1/(k:ℝ))/p :=
      div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hA (by intros; positivity)) (Nat.cast_nonneg _)
    _ = _ := by simp [harmonic_eq_sum_Icc]

/-- Signed divisor expansion after subtracting the mean of each intermediate divisor. -/
def divisorResidual {ι : Type*} (I : Finset ι) (V : Finset ℕ) (s r : ι → ℕ)
    (b : ℕ → ℕ) (w : ι → ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ I, ∑ d ∈ V, w i d*centeredRow (s i) d (r i) (b d) k

private def rationalAverage {ι : Type*} (I : Finset ι) (V : Finset ℕ) (s r : ι → ℕ)
    (b : ℕ → ℕ) (w : ι → ℕ → ℝ) (a : ℤ) (q : ℕ) : ℂ :=
  ∑ i ∈ I, ∑ d ∈ V, (w i d:ℂ)*centeredCoefficient a q (s i) d (r i) (b d)

private theorem average_bound {ι : Type*} (I : Finset ι) (V : Finset ℕ) (s r : ι → ℕ)
    (b : ℕ → ℕ) (w : ι → ℕ → ℝ) (a : ℤ) {q P D : ℕ} (hq : 0<q) (hP : 0<P)
    (hI : ∀ i ∈ I, ∀ p, p.Prime → p∣s i → p≤P)
    (hD : V ⊆ Icc 1 D) (hV : ∀ d ∈ V, ∀ p, p.Prime → p∣d → P<p)
    (hw : ∀ i ∈ I, ∀ d ∈ V, |w i d|≤1) :
    ‖rationalAverage I V s r b w a q‖ ≤ (∑ i ∈ I, 1/(s i:ℝ))*((harmonic D:ℝ)/P) := by
  have cop i (hi : i∈I) d (hd : d∈V) : (s i).Coprime d :=
    Nat.coprime_of_dvd fun p hp hs hv => (not_lt_of_ge (hI i hi p hp hs)) (hV d hd p hp hv)
  by_cases hbig : ∃ p, p.Prime ∧ p∣q ∧ P<p
  · obtain ⟨p,hp,hpq,hpP⟩ := hbig
    apply (norm_sum_le ..).trans
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ d ∈ V, 1/(s i:ℝ)*(if p∣d then 1/(d:ℝ) else 0) := by
        apply sum_le_sum
        intro d hd
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        apply (mul_le_of_le_one_left (norm_nonneg _) (hw i hi d hd)).trans
        have hc := centeredCoefficient_bound (a:=a) (r:=r i) (b:=b d) hq (cop i hi d hd) hp hpq
          (fun hs => (not_lt_of_ge (hI i hi p hp hs)) hpP)
        by_cases hpd : p∣d <;> simpa [hpd,mul_inv_rev,mul_comm] using hc
      _ = (1/(s i:ℝ))*(∑ d ∈ V, if p∣d then 1/(d:ℝ) else 0) := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ((harmonic_multiples D p hp.pos V hD).trans
        (div_le_div_of_nonneg_left (DivisorSquareMean.real_harmonic_nonneg D)
          (Nat.cast_pos.mpr hP) (by exact_mod_cast hpP.le))) (by positivity)
  · have hz : rationalAverage I V s r b w a q=0 := by
      apply sum_eq_zero
      intro i hi
      apply sum_eq_zero
      intro d hd
      have hqd : q.Coprime d := Nat.coprime_of_dvd fun p hp hpq hpd => hbig ⟨p,hp,hpq,hV d hd p hp hpd⟩
      have hc : q∣s i ∨ ¬q∣s i*d := by
        by_cases hh : q∣s i*d
        · exact Or.inl (hqd.dvd_of_dvd_mul_right hh)
        · exact Or.inr hh
      rw [coefficient_cancels hq (cop i hi d hd) hc,mul_zero]
    rw [hz,norm_zero]
    exact mul_nonneg (sum_nonneg fun _ _ => by positivity)
      (div_nonneg (DivisorSquareMean.real_harmonic_nonneg D) (Nat.cast_nonneg _))

private theorem mixed_prefix {ι : Type*} (I : Finset ι) (V : Finset ℕ) (s r : ι → ℕ)
    (b : ℕ → ℕ) (w : ι → ℕ → ℝ) (a : ℤ) (q T : ℕ) (hq : 0<q)
    (hc : IsCoprime a (q:ℤ)) (hs : ∀ i ∈ I, 0<s i) (hd : ∀ d ∈ V, 0<d)
    (hcop : ∀ i ∈ I, ∀ d ∈ V, (s i).Coprime d) (hw : ∀ i ∈ I, ∀ d ∈ V, |w i d|≤1) :
    ‖∑ k ∈ range (T+1), (RealPhase.phase ((a:ℝ)/q*k)*(divisorResidual I V s r b w k:ℂ)-
      rationalAverage I V s r b w a q)‖ ≤ 2*q*I.card*V.card := by
  let e := fun k : ℕ => RealPhase.phase ((a:ℝ)/q*k)
  let g := fun i d k => e k*(centeredRow (s i) d (r i) (b d) k:ℂ)-centeredCoefficient a q (s i) d (r i) (b d)
  have he (k : ℕ) : e k*(divisorResidual I V s r b w k:ℂ)-rationalAverage I V s r b w a q =
      ∑ i ∈ I, ∑ d ∈ V, (w i d:ℂ)*g i d k := by
    simp only [divisorResidual,rationalAverage,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro d _
    dsimp only [g]
    ring
  change ‖∑ k ∈ range (T+1), (e k*(divisorResidual I V s r b w k:ℂ)-_)‖≤_
  simp_rw [he]
  rw [sum_comm]
  simp_rw [sum_comm (s:=range (T+1)) (t:=V)]
  simp_rw [←mul_sum]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _i ∈ I, ∑ _d ∈ V, 2*(q:ℝ) := by
      apply sum_le_sum
      intro i hi
      apply (norm_sum_le ..).trans
      apply sum_le_sum
      intro d hd'
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw i hi d hd')).trans
        (centered_prefix a q (s i) d (r i) (b d) T hq (hs i hi) (hd d hd') hc (hcop i hi d hd'))
    _ = _ := by simp; ring

private theorem displaced_prefix {ι : Type*} (I : Finset ι) (V : Finset ℕ) (s r : ι → ℕ)
    (b : ℕ → ℕ) (w : ι → ℕ → ℝ) (X T : ℕ) (hTX : T≤X) (θ : ℝ) {P D : ℕ} (hP : 0<P)
    (hs : ∀ i ∈ I, 0<s i) (hI : ∀ i ∈ I, ∀ p, p.Prime → p∣s i → p≤P)
    (hD : V ⊆ Icc 1 D) (hV : ∀ d ∈ V, ∀ p, p.Prime → p∣d → P<p)
    (hw : ∀ i ∈ I, ∀ d ∈ V, |w i d|≤1) :
    ‖∑ k ∈ range (T+1), RealPhase.phase (θ*k)*(divisorResidual I V s r b w k:ℂ)‖ ≤
      2*(1+2*Real.pi)*((X.sqrt+1:ℕ):ℝ)*I.card*V.card+
        (X+1:ℝ)*(∑ i ∈ I, 1/(s i:ℝ))*((harmonic D:ℝ)/P) := by
  let K := X.sqrt+1
  have hK : 0<K := Nat.succ_pos _
  obtain ⟨v,hv,hvK⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hK
  let α := (v.num:ℝ)/v.den
  let β := θ-α
  let C := rationalAverage I V s r b w v.num v.den
  let W := divisorResidual I V s r b w
  let g := fun k : ℕ => RealPhase.phase (α*k)*(W k:ℂ)-C
  have hc : IsCoprime v.num (v.den:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using v.reduced)
  have hcop i (hi : i∈I) d (hd : d∈V) : (s i).Coprime d :=
    Nat.coprime_of_dvd fun p hp h₁ h₂ => (not_lt_of_ge (hI i hi p hp h₁)) (hV d hd p hp h₂)
  have hsum (u : ℕ) (_ : u≤T) : ‖∑ k ∈ range (u+1), g k‖ ≤ 2*v.den*I.card*V.card :=
    mixed_prefix I V s r b w v.num v.den u v.pos hc hs (fun d hd => (mem_Icc.mp (hD hd)).1) hcop hw
  have hAbel := ConductorArcs.phase_partial_sums β g hsum
  have he (k : ℕ) : RealPhase.phase (θ*k)*(W k:ℂ) =
      RealPhase.phase (β*k)*g k+RealPhase.phase (β*k)*C := by
    dsimp only [g]
    rw [←show β*k+α*k=θ*k by dsimp only [β]; ring,RealPhase.phase_add]
    ring
  change ‖∑ k ∈ range (T+1), RealPhase.phase (θ*k)*(W k:ℂ)‖ ≤ _
  simp_rw [he]
  rw [sum_add_distrib,←sum_mul]
  apply (norm_add_le ..).trans
  apply add_le_add
  · have hK' : (0:ℝ)<K := Nat.cast_pos.mpr hK
    have hq : (0:ℝ)<v.den := Nat.cast_pos.mpr v.pos
    have hqK : (v.den:ℝ)≤K := by exact_mod_cast hvK
    have hT : (T:ℝ)≤(K:ℝ)^2 := by exact_mod_cast hTX.trans (Nat.lt_succ_sqrt' X).le
    have hβ : |β|≤1/((K:ℝ)*v.den) := by
      rw [Rat.cast_def] at hv
      exact hv.trans (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith : (K:ℝ)≤K+1) hq.le))
    have htq : |β| *T*v.den ≤ K := calc
      _ ≤ (1/((K:ℝ)*v.den))*(K:ℝ)^2*v.den :=
        mul_le_mul_of_nonneg_right (mul_le_mul hβ hT (Nat.cast_nonneg _) (by positivity)) hq.le
      _ = K := by field_simp
    apply hAbel.trans
    calc
      _ = 2*((v.den:ℝ)+2*Real.pi*(|β| *T*v.den))*I.card*V.card := by ring
      _ ≤ 2*((K:ℝ)+2*Real.pi*K)*I.card*V.card := by gcongr
      _ = _ := by dsimp only [K]; ring
  · rw [norm_mul]
    have hcC := average_bound I V s r b w v.num v.pos hP hI hD hV hw
    have hgeom : ‖∑ k ∈ range (T+1), RealPhase.phase (β*k)‖ ≤ (X:ℝ)+1 := by
      apply (norm_sum_le ..).trans
      simpa [RealPhase.norm_phase] using (by exact_mod_cast Nat.succ_le_succ hTX : ((T+1:ℕ):ℝ)≤(X:ℝ)+1)
    exact (mul_le_mul hgeom hcC (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Uniform removal of the intermediate divisor on the whole circle. A prime of
the rational denominator above P must divide the intermediate divisor. Its
reciprocal gives the saving in the main term, even on exact rational arcs. -/
theorem whole_circle_divisor_removal {ι : Type*} (I : Finset ι) (V : Finset ℕ) (s r : ι → ℕ)
    (b : ℕ → ℕ) (w : ι → ℕ → ℝ) (L X : ℕ) (hLX : L≤X) (θ : ℝ) {P D : ℕ} (hP : 0<P)
    (hs : ∀ i ∈ I, 0<s i) (hI : ∀ i ∈ I, ∀ p, p.Prime → p∣s i → p≤P)
    (hD : V ⊆ Icc 1 D) (hV : ∀ d ∈ V, ∀ p, p.Prime → p∣d → P<p)
    (hw : ∀ i ∈ I, ∀ d ∈ V, |w i d|≤1) :
    ‖SwitchedArcs.phaseWindow L X θ (divisorResidual I V s r b w)‖ ≤
      4*(1+2*Real.pi)*((X.sqrt+1:ℕ):ℝ)*I.card*V.card+
        2*(X+1:ℝ)*(∑ i ∈ I, 1/(s i:ℝ))*((harmonic D:ℝ)/P) := by
  let f := fun k : ℕ => RealPhase.phase (θ*k)*(divisorResidual I V s r b w k:ℂ)
  have hsub : range (L+1) ⊆ range (X+1) := range_mono (Nat.succ_le_succ hLX)
  have hset : range (X+1) \ range (L+1)=Ioc L X := by
    ext k
    simp only [mem_sdiff,mem_range,mem_Ioc]
    omega
  have he : SwitchedArcs.phaseWindow L X θ (divisorResidual I V s r b w) =
      (∑ k ∈ range (X+1), f k)-(∑ k ∈ range (L+1), f k) := by
    rw [←sum_sdiff_eq_sub hsub,hset]
    apply sum_congr rfl
    intro k _
    rw [HyperbolaCorrelation.phase_eq_vaughan,VaughanBilinear.phase_eq_geometric_phase]
    exact mul_comm ..
  rw [he]
  apply ((norm_sub_le ..).trans (add_le_add
    (displaced_prefix I V s r b w X X le_rfl θ hP hs hI hD hV hw)
    (displaced_prefix I V s r b w X L hLX θ hP hs hI hD hV hw))).trans_eq
  ring

private def occurs (i : ℕ×ℕ) : Prop := ∃ k : ℕ, i.1∣k ∧ i.2∣k+2

private def shortRows (E F : Finset ℕ) := (E ×ˢ F).filter occurs

private def start (i : ℕ×ℕ) : ℕ := if h : occurs i then h.choose else 0

private theorem start_spec {i : ℕ×ℕ} (h : occurs i) : i.1∣start i ∧ i.2∣start i+2 := by
  simpa [start,h] using h.choose_spec

private theorem short_class {i : ℕ×ℕ} (hi : occurs i) (k : ℕ) :
    Nat.ModEq (i.1.lcm i.2) k (start i) ↔ i.1∣k ∧ i.2∣k+2 := by
  obtain ⟨he,hf⟩ := start_spec hi
  rw [←Nat.modEq_and_modEq_iff_modEq_lcm]
  have h₁ := Nat.modEq_zero_iff_dvd.mpr he
  have h₂ := Nat.modEq_zero_iff_dvd.mpr hf
  refine and_congr ⟨fun h => Nat.modEq_zero_iff_dvd.mp (h.trans h₁),
    fun h => (Nat.modEq_zero_iff_dvd.mpr h).trans h₁.symm⟩ ?_
  exact ⟨fun h => Nat.modEq_zero_iff_dvd.mp ((h.add_right 2).trans h₂),
    fun h => ((Nat.modEq_zero_iff_dvd.mpr h).trans h₂.symm).add_right_cancel' 2⟩

private def negativeShift (d c : ℕ) : ℕ := (-(c:ZMod d)).val

private theorem shift_class {d : ℕ} (hd : 0<d) (c k : ℕ) :
    Nat.ModEq d k (negativeShift d c) ↔ d∣k+c := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [←ZMod.natCast_eq_zero_iff,←ZMod.natCast_eq_natCast_iff,negativeShift,ZMod.natCast_zmod_val,
      Nat.cast_add,eq_neg_iff_add_eq_zero]

/-- Two short divisor weights at distance two times the middle divisor weight
with its real mean removed. The middle weight can act on either translate. -/
def shiftedDescent (E F V : Finset ℕ) (u v w : ℕ → ℝ) (c k : ℕ) : ℝ :=
  CommonModel.progressionWeight E u k * CommonModel.progressionWeight F v (k+2) *
    (CommonModel.progressionWeight V w (k+c) - ∑ d ∈ V, w d/d)

private theorem expansion (E F V : Finset ℕ) (u v w : ℕ → ℝ) (c k : ℕ) (hd : ∀ d ∈ V,0<d) :
    shiftedDescent E F V u v w c k = divisorResidual (shortRows E F) V (fun i => i.1.lcm i.2)
      start (fun d => negativeShift d c) (fun i d => u i.1*v i.2*w d) k := by
  let f := fun e => if e∣k then u e else 0
  let g := fun e => if e∣k+2 then v e else 0
  let z := fun d => (if d∣k+c then w d else 0)-w d/d
  have hx : shiftedDescent E F V u v w c k =
      ∑ i ∈ E ×ˢ F, ∑ d ∈ V, f i.1*g i.2*z d := by
    calc
      _ = (∑ i ∈ E ×ˢ F, f i.1*g i.2)*(∑ d ∈ V,z d) := by
        simp only [shiftedDescent,CommonModel.progressionWeight,f,g,z,sum_sub_distrib,sum_product,
          ←mul_sum,←sum_mul]
      _ = _ := by simp only [sum_mul,mul_sum]; exact sum_comm
  rw [hx,divisorResidual,shortRows,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : occurs i
  · rw [ite_eq_left hi]
    apply sum_congr rfl
    intro d hd'
    dsimp only [centeredRow]
    simp only [short_class hi,shift_class (hd d hd')]
    by_cases he : i.1∣k <;> by_cases hf : i.2∣k+2 <;> by_cases hh : d∣k+c <;>
      simp [f,g,z,he,hf,hh] <;> ring
  · rw [ite_eq_right hi]
    apply sum_eq_zero
    intro d _
    by_cases he : i.1∣k
    · have hf : ¬i.2∣k+2 := fun h => hi ⟨k,he,h⟩
      simp [g,hf]
    · simp [f,he]

private theorem short_mass {E F : Finset ℕ} {S : ℕ} (hE : E⊆Icc 1 S) (hF : F⊆Icc 1 S) :
    ∑ i ∈ shortRows E F, 1/(i.1.lcm i.2:ℝ) ≤ 2*(harmonic S:ℝ)^2 := by
  let I := shortRows E F
  have hterm i (hi : i∈I) : 1/(i.1.lcm i.2:ℝ) ≤ 2*(1/(i.1:ℝ))*(1/(i.2:ℝ)) := by
    obtain ⟨hprod,hocc⟩ := mem_filter.mp hi
    obtain ⟨he,hf⟩ := mem_product.mp hprod
    have he' : 0 < i.1 := (mem_Icc.mp (hE he)).1
    have hf' : 0 < i.2 := (mem_Icc.mp (hF hf)).1
    obtain ⟨k,hek,hfk⟩ := hocc
    have hd := (Nat.dvd_add_right ((Nat.gcd_dvd_left i.1 i.2).trans hek)).mp ((Nat.gcd_dvd_right i.1 i.2).trans hfk)
    have htwo : (i.1.gcd i.2:ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_dvd (by decide : 0<2) hd
    have hprod' : (i.1.gcd i.2:ℝ)*(i.1.lcm i.2:ℝ)=(i.1:ℝ)*i.2 := by exact_mod_cast Nat.gcd_mul_lcm i.1 i.2
    calc
      _ = (i.1.gcd i.2:ℝ)/((i.1:ℝ)*i.2) := by
        rw [←hprod',div_mul_eq_div_div,div_self (by exact_mod_cast (Nat.gcd_pos_of_pos_left i.2 he').ne')]
      _ ≤ 2/((i.1:ℝ)*i.2) := div_le_div_of_nonneg_right htwo (by positivity)
      _ = _ := by ring
  have hsub : I ⊆ (Icc 1 S) ×ˢ (Icc 1 S) := fun _ hi =>
    mem_product.mpr ⟨hE (mem_product.mp (mem_filter.mp hi).1).1,hF (mem_product.mp (mem_filter.mp hi).1).2⟩
  calc
    _ ≤ ∑ i ∈ I, 2*(1/(i.1:ℝ))*(1/(i.2:ℝ)) := sum_le_sum hterm
    _ ≤ ∑ i ∈ (Icc 1 S) ×ˢ (Icc 1 S), 2*(1/(i.1:ℝ))*(1/(i.2:ℝ)) :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = _ := by simp [sum_product,←mul_sum,←sum_mul,harmonic_eq_sum_Icc,pow_two,mul_assoc]

/-- Full-circle estimate for the two actual shifted divisor polynomials, with
the intermediate divisor at any shift. Every compatible pair is counted,
including the even pairs whose common divisor is two. -/
theorem shifted_descent_bound (E F V : Finset ℕ) (u v w : ℕ → ℝ) (L X c : ℕ) (hLX : L≤X)
    (θ : ℝ) {P S D : ℕ} (hP : 0<P) (hE : E⊆Icc 1 S) (hF : F⊆Icc 1 S) (hV : V⊆Icc 1 D)
    (he : ∀ e ∈ E, ∀ p, p.Prime → p∣e → p≤P) (hf : ∀ f ∈ F, ∀ p, p.Prime → p∣f → p≤P)
    (hd : ∀ d ∈ V, ∀ p, p.Prime → p∣d → P<p)
    (hu : ∀ e ∈ E, |u e|≤1) (hv : ∀ f ∈ F, |v f|≤1) (hw : ∀ d ∈ V, |w d|≤1) :
    ‖SwitchedArcs.phaseWindow L X θ (shiftedDescent E F V u v w c)‖ ≤
      4*(1+2*Real.pi)*((X.sqrt+1:ℕ):ℝ)*S^2*D+
        4*(X+1:ℝ)*(harmonic S:ℝ)^2*((harmonic D:ℝ)/P) := by
  let I := shortRows E F
  have mem i (hi : i∈I) : i.1∈E ∧ i.2∈F := mem_product.mp (mem_filter.mp hi).1
  have hpos i (hi : i∈I) : 0 < i.1.lcm i.2 :=
    Nat.lcm_pos (mem_Icc.mp (hE (mem i hi).1)).1 (mem_Icc.mp (hF (mem i hi).2)).1
  have hs i (hi : i∈I) p (hp : p.Prime) (hh : p∣i.1.lcm i.2) : p≤P :=
    (hp.dvd_lcm.mp hh).elim (he _ (mem i hi).1 _ hp) (hf _ (mem i hi).2 _ hp)
  have hcoeff i (hi : i∈I) d (hd' : d∈V) : |u i.1*v i.2*w d|≤1 := by
    simp only [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _)
      (hu _ (mem i hi).1)).trans (hv _ (mem i hi).2))).trans (hw d hd')
  have hI : (I.card:ℝ)≤(S:ℝ)^2 := by
    have hs := (card_filter_le (E ×ˢ F) occurs).trans
      ((le_of_eq (card_product E F)).trans (Nat.mul_le_mul (card_le_card hE) (card_le_card hF)))
    simpa [I,shortRows,Nat.card_Icc,pow_two] using (Nat.cast_le (α:=ℝ)).mpr hs
  have hD : (V.card:ℝ)≤D := by exact_mod_cast (by simpa [Nat.card_Icc] using card_le_card hV : V.card≤D)
  rw [funext (fun k => expansion E F V u v w c k (fun _ hh => (mem_Icc.mp (hV hh)).1))]
  apply (whole_circle_divisor_removal I V _ start _ _ L X hLX θ hP hpos hs hV hd hcoeff).trans
  have hh := short_mass hE hF
  have h₁ := DivisorSquareMean.real_harmonic_nonneg D
  apply add_le_add
  · gcongr
  · calc
      _ ≤ 2*(X+1:ℝ)*(2*(harmonic S:ℝ)^2)*((harmonic D:ℝ)/P) := by gcongr
      _ = _ := by ring

open Filter

/-- The middle sieve level may reach X to the power two fifths after both short
levels have been included. The bound holds at every real frequency. -/
theorem shifted_descent_power (γ : ℝ) (hγ : 0<γ) (hγ' : γ≤1/12) :
    ∀ᶠ X : ℕ in atTop, ∀ (L c P S D : ℕ), L≤X → S≤X → D≤X → (X:ℝ)^γ≤P →
      (S:ℝ)^2*D≤(X:ℝ)^(2/5:ℝ) → ∀ (E F V : Finset ℕ) (u v w : ℕ → ℝ),
        E⊆Icc 1 S → F⊆Icc 1 S → V⊆Icc 1 D →
        (∀ e ∈ E, ∀ p, p.Prime → p∣e → p≤P) → (∀ f ∈ F, ∀ p, p.Prime → p∣f → p≤P) →
        (∀ d ∈ V, ∀ p, p.Prime → p∣d → P<p) →
        (∀ e ∈ E, |u e|≤1) → (∀ f ∈ F, |v f|≤1) → (∀ d ∈ V, |w d|≤1) →
        ∀ θ : ℝ, ‖SwitchedArcs.phaseWindow L X θ (shiftedDescent E F V u v w c)‖ ≤ (X:ℝ)^(1-γ/2) := by
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [hl,eventually_ge_atTop (1:ℕ),CommonModel.logs_below_power 0
    (by positivity : 0<16*(1+2*Real.pi)) (by norm_num : (0:ℝ)<1/24),
    CommonModel.logs_below_power 3 (by norm_num : (0:ℝ)<128) (by positivity : 0<γ/2)] with X hl hx hc ht
  intro L c P S D hLX hS hD hP hsize E F V u v w hE hF hV he hf hd hu hv hw θ
  have hx' : (1:ℝ)≤X := by exact_mod_cast hx
  have hx₀ : 0<(X:ℝ) := zero_lt_one.trans_le hx'
  have hP₀ : 0<(P:ℝ) := (Real.rpow_pos_of_pos hx₀ γ).trans_le hP
  apply (shifted_descent_bound E F V u v w L X c hLX θ (Nat.cast_pos.mp hP₀) hE hF hV he hf hd hu hv hw).trans
  have hsqrt : ((X.sqrt+1:ℕ):ℝ)≤2*(X:ℝ)^(1/2:ℝ) := by
    have hh : (X.sqrt:ℝ)≤Real.sqrt X := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' X)
    have h₁ := Real.one_le_rpow hx' (by norm_num : (0:ℝ)≤1/2)
    rw [Real.sqrt_eq_rpow] at hh
    push_cast
    linarith
  have hH (j : ℕ) (hj : j≤X) : (harmonic j:ℝ)≤2*Real.log X := by
    change 1≤Real.log (X:ℝ) at hl
    exact (DivisorSquareMean.real_harmonic_mono hj).trans
      ((harmonic_le_one_add_log X).trans (by linarith))
  have hlog' : 0≤Real.log (X:ℝ) := Real.log_nonneg hx'
  have hscale : 16*(1+2*Real.pi)≤(X:ℝ)^(1/24:ℝ) := by simpa using hc
  have hA : 2*(4*(1+2*Real.pi)*((X.sqrt+1:ℕ):ℝ)*(S:ℝ)^2*D)≤(X:ℝ)^(1-γ/2) := calc
    _ = (8*(1+2*Real.pi)*((X.sqrt+1:ℕ):ℝ))*((S:ℝ)^2*D) := by ring
    _ ≤ (8*(1+2*Real.pi)*(2*(X:ℝ)^(1/2:ℝ)))*(X:ℝ)^(2/5:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by positivity)) hsize (by positivity) (by positivity)
    _ = (16*(1+2*Real.pi))*((X:ℝ)^(1/2:ℝ)*(X:ℝ)^(2/5:ℝ)) := by ring
    _ ≤ (X:ℝ)^(1/24:ℝ)*((X:ℝ)^(1/2:ℝ)*(X:ℝ)^(2/5:ℝ)) :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ ≤ _ := by rw [←Real.rpow_add hx₀,←Real.rpow_add hx₀]; apply Real.rpow_le_rpow_of_exponent_le hx'; linarith
  have hHpow := mul_le_mul (pow_le_pow_left₀ (DivisorSquareMean.real_harmonic_nonneg S) (hH S hS) 2)
    (hH D hD) (DivisorSquareMean.real_harmonic_nonneg D) (by positivity)
  have hB : 2*(4*(X+1:ℝ)*(harmonic S:ℝ)^2*((harmonic D:ℝ)/P))≤(X:ℝ)^(1-γ/2) := by
    have hab : 2*(4*(X+1:ℝ)*(harmonic S:ℝ)^2*(harmonic D:ℝ)) ≤ (X:ℝ)*(128*(Real.log X)^3) := calc
      _ = (8*((X:ℝ)+1))*((harmonic S:ℝ)^2*(harmonic D:ℝ)) := by ring
      _ ≤ (8*(2*(X:ℝ)))*((2*Real.log X)^2*(2*Real.log X)) :=
        mul_le_mul (by linarith) hHpow (mul_nonneg (sq_nonneg _) (DivisorSquareMean.real_harmonic_nonneg D)) (by positivity)
      _ = _ := by ring
    rw [show 2*(4*(X+1:ℝ)*(harmonic S:ℝ)^2*((harmonic D:ℝ)/P))=
        (2*(4*(X+1:ℝ)*(harmonic S:ℝ)^2*(harmonic D:ℝ)))/P by ring]
    apply (div_le_iff₀ hP₀).mpr
    calc
      _ ≤ (X:ℝ)*(X:ℝ)^(γ/2) := hab.trans (mul_le_mul_of_nonneg_left ht hx₀.le)
      _ = (X:ℝ)^(1-γ/2)*(X:ℝ)^γ := by
        rw [mul_comm (X:ℝ),←Real.rpow_add_one hx₀.ne',←Real.rpow_add hx₀]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)
  linarith only [hA,hB]

def inWindow (L X : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ := if k∈Ioc L X then f k else 0

/-- An all-frequency estimate gives exceptions for the ordinary antidiagonal
convolution. In the central target interval the cyclic difference is the
ordinary natural difference for every summation index in the window. -/
theorem natural_convolution_exceptions (L X : ℕ) (f h : ℕ → ℝ) {B H t : ℝ} (ht : 0<t)
    (hF : ∀ θ : ℝ, ‖SwitchedArcs.phaseWindow L X θ f‖≤B) (hh : ∀ k≤2*X, |h k|≤H) :
    ∃ E : Finset ℕ, (E.card:ℝ)*t^2≤B^2*((2*X+1:ℕ):ℝ)*H^2 ∧
      ∀ n : ℕ, X≤n → n≤2*X → n∉E → |convolution (inWindow L X f) h n|≤t := by
  let m := 2*X+1
  let : NeZero m := ⟨Nat.succ_ne_zero _⟩
  let z := fun k : ℕ => (inWindow L X f k:ℂ)
  let test := fun a : ZMod m => (h a.val:ℂ)
  let F := fun b : ZMod m => PrimeFourier.exponentialSum X z (b.val/m)
  let G := PrimeFourier.band univ F test
  have hF' (b : ZMod m) (_ : b∈(univ:Finset (ZMod m))) : ‖F b‖≤B := by
    have he : F b=SwitchedArcs.phaseWindow L X (b.val/m) f := by
      have hI : (range (X+1)).filter (fun k => k∈Ioc L X)=Ioc L X := by
        ext k
        simp only [mem_filter,mem_range,mem_Ioc]
        omega
      rw [SwitchedArcs.phaseWindow,←hI,sum_filter]
      apply sum_congr rfl
      intro k _
      by_cases hk : k∈Ioc L X
      · simp only [z,inWindow,ite_eq_left hk,HyperbolaCorrelation.phase_eq_vaughan,mul_comm (k:ℝ)]
      · simp only [z,inWindow,ite_eq_right hk,Complex.ofReal_zero,zero_mul]
    rw [he]
    exact hF _
  have hmass : ∑ a : ZMod m, ‖test a‖^2 ≤ (m:ℝ)*H^2 := calc
    _ ≤ ∑ _a : ZMod m, H^2 := sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (by
      have hval : a.val<2*X+1 := a.val_lt
      simpa only [test,Complex.norm_real,Real.norm_eq_abs] using hh a.val (by omega)) 2
    _ = _ := by simp [ZMod.card]
  have henergy := (PrimeFourier.band_energy univ F test hF').trans (mul_le_mul_of_nonneg_left hmass (sq_nonneg _))
  let V := univ.filter (fun a : ZMod m => t<‖G a‖)
  have hV : (V.card:ℝ)*t^2≤B^2*(m:ℝ)*H^2 := calc
    _ = ∑ _a ∈ V, t^2 := by simp
    _ ≤ ∑ a ∈ V, ‖G a‖^2 := sum_le_sum fun _ ha => pow_le_pow_left₀ ht.le (mem_filter.mp ha).2.le 2
    _ ≤ ∑ a : ZMod m, ‖G a‖^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ ≤ _ := henergy.trans_eq (by ring)
  refine ⟨V.image ZMod.val, (mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_image_le (s:=V) (f:=ZMod.val) : ((V.image ZMod.val).card:ℝ)≤V.card) (sq_nonneg t)).trans hV,?_⟩
  intro n hXn hn hnE
  have hnm : n < m := Nat.lt_succ_of_le hn
  have hg : ‖G (n:ZMod m)‖≤t := le_of_not_gt (fun hx => hnE
    (mem_image.mpr ⟨(n:ZMod m),mem_filter.mpr ⟨mem_univ _,hx⟩,ZMod.val_natCast_of_lt hnm⟩))
  have empty_band : PrimeFourier.band ∅ F test (n:ZMod m)=0 := by
    change (m:ℂ)⁻¹*(∑ b : ZMod m, (if b∈(∅:Finset (ZMod m)) then _ else 0)*_) = 0
    simp
  have hp := PrimeFourier.band_partition X z test univ (n:ZMod m)
  change G (n:ZMod m) + PrimeFourier.band univᶜ F test (n:ZMod m) = _ at hp
  rw [Finset.compl_univ,empty_band,add_zero] at hp
  have he : G (n:ZMod m)=(convolution (inWindow L X f) h n:ℂ) := by
    rw [hp,convolution,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Complex.ofReal_sum]
    simp only [Complex.ofReal_mul]
    calc
      _ = ∑ k ∈ range (X+1), z k*(h (n-k):ℂ) := by
        apply sum_congr rfl
        intro k hk
        have hkn : k≤n := (Nat.le_of_lt_succ (mem_range.mp hk)).trans hXn
        simp only [test,←Nat.cast_sub hkn,ZMod.val_natCast_of_lt ((Nat.sub_le n k).trans_lt hnm)]
      _ = _ := by
        apply sum_subset (range_mono (Nat.succ_le_succ hXn))
        intro k _ hk
        have hcut : k∉Ioc L X := fun h => hk (mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp h).2))
        simp only [z,inWindow,ite_eq_right hcut,Complex.ofReal_zero,zero_mul]
  simpa only [he,Complex.norm_real,Real.norm_eq_abs] using hg

private theorem shifted_logs (j : ℕ) {C η : ℝ} (hC : 0<C) (hη : 0<η) :
    ∀ᶠ X : ℕ in atTop, C*(Real.log (X+2:ℕ))^j ≤ (X:ℝ)^η := by
  filter_upwards [CommonModel.logs_below_power j (mul_pos hC (by positivity : 0<(2:ℝ)^j)) hη,
    eventually_ge_atTop (3:ℕ)] with X hb hX
  have hx : 0<(X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : Real.log (X+2:ℕ)≤2*Real.log (X:ℝ) :=
    (Real.log_le_log (by exact_mod_cast (show 0<X+2 by omega) : (0:ℝ)<(X+2:ℕ))
      (by exact_mod_cast (show X+2≤X^2 by nlinarith [Nat.mul_le_mul_right X hX]) : ((X+2:ℕ):ℝ)≤(X:ℝ)^2)).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have hpos := Real.log_natCast_nonneg (X+2)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hlog j) hC.le).trans
  simpa only [mul_pow,mul_assoc] using hb

/-- For the intermediate sieve itself this is an ordinary one-sided
convolution comparison on the full target block. Its error uses a quarter of
the same two-form model convolution with the two cubic restrictions. -/
theorem intermediate_sieve_comparison (ρ γ : ℝ) (hρ : 0<ρ) (hγ : 0<γ) (hγ' : γ≤1/12) (j : ℕ) :
    ∃ U₀ : ℕ, 0<U₀ ∧ ∀ U : ℕ, U₀≤U → ∀ᶠ X : ℕ in atTop,
      let l := Real.log (X+2:ℕ)
      let model := fun k => (ρ/l^2)*RoughModel.modelWeight X (FareyBrun.cut X U) k
      let err := fun n => convolution (restrictCubes 7 model) (restrictCubes 13 model) n/4
      let targets := (Icc X (2*X)).filter (fun n => 5*X≤4*n ∧ 4*n≤7*X ∧ Nat.mod n 6=4 ∧ Compatible n)
      ∀ (L c P S D : ℕ), L≤X → S≤X → D≤X → (X:ℝ)^γ≤P → (S:ℝ)^2*D≤(X:ℝ)^(2/5:ℝ) →
        ∀ (E F V : Finset ℕ) (u v w : ℕ → ℝ), E⊆Icc 1 S → F⊆Icc 1 S → V⊆Icc 1 D →
        (∀ e ∈ E, ∀ p, p.Prime → p∣e → p≤P) → (∀ f ∈ F, ∀ p, p.Prime → p∣f → p≤P) →
        (∀ d ∈ V, ∀ p, p.Prime → p∣d → P<p) →
        (∀ e ∈ E, |u e|≤1) → (∀ f ∈ F, |v f|≤1) → (∀ d ∈ V, |w d|≤1) →
        let pre := fun k => CommonModel.progressionWeight E u k*CommonModel.progressionWeight F v (k+2)
        SieveComparison targets ⌊(X:ℝ)^(1-γ/2)⌋₊
          (inWindow L X (fun k => pre k*CommonModel.progressionWeight V w (k+c)))
          (inWindow L X (fun k => pre k*(∑ d ∈ V, w d/d))) (fun _ => l^j) err := by
  obtain ⟨U₀,hU₀,c₀,hc₀,hm⟩ := ChenSieve.raw_model_square_margin ρ hρ j
  refine ⟨U₀,hU₀,?_⟩
  intro U hU
  filter_upwards [shifted_descent_power γ hγ hγ',hm U hU,shifted_logs (j*2)
    (by norm_num : (0:ℝ)<3) (by positivity : 0<γ/8),shifted_logs 4 (inv_pos.mpr hc₀)
    (by positivity : 0<γ/8),eventually_ge_atTop (1:ℕ)] with X hb hm' hmass hlog hx
  let l := Real.log (X+2:ℕ)
  let t := (X:ℝ)^(1-γ/8)
  let B := (X:ℝ)^(1-γ/2)
  have hx' : (1:ℝ)≤X := by exact_mod_cast hx
  have hx₀ : 0<(X:ℝ) := zero_lt_one.trans_le hx'
  have hl : 0<l := Real.log_pos (by exact_mod_cast (show 1<X+2 by omega))
  have ht : 0<t := Real.rpow_pos_of_pos hx₀ _
  have hH : ((2*X+1:ℕ):ℝ)*(l^j)^2 ≤ (X:ℝ)^(1+γ/8) := calc
    _ ≤ (3*(X:ℝ))*l^(j*2) := by rw [pow_mul]; gcongr; push_cast; linarith
    _ ≤ (X:ℝ)*(X:ℝ)^(γ/8) := (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hmass hx₀.le)
    _ = _ := by rw [mul_comm,←Real.rpow_add_one hx₀.ne',add_comm]
  have htmodel : t≤c₀*X/l^4 := by
    have hp : l^4≤c₀*(X:ℝ)^(γ/8) := by
      have hh := mul_le_mul_of_nonneg_left hlog hc₀.le
      simpa only [←mul_assoc,mul_inv_cancel₀ hc₀.ne',one_mul,l] using hh
    apply (le_div_iff₀ (pow_pos hl _)).mpr
    calc
      _ ≤ t*(c₀*(X:ℝ)^(γ/8)) := mul_le_mul_of_nonneg_left hp ht.le
      _ = _ := by dsimp only [t]; rw [mul_left_comm,←Real.rpow_add hx₀,sub_add_cancel,Real.rpow_one]
  dsimp only
  intro L c P S D hLX hS hD hP hsize E F V u v w hE hF hV he hf hd hu hv hw h hh
  let pre := fun k => CommonModel.progressionWeight E u k*CommonModel.progressionWeight F v (k+2)
  let full := inWindow L X (fun k => pre k*CommonModel.progressionWeight V w (k+c))
  let avg := inWindow L X (fun k => pre k*(∑ d ∈ V, w d/d))
  have hdiff (k : ℕ) : inWindow L X (shiftedDescent E F V u v w c) k=full k-avg k := by
    dsimp only [full,avg,inWindow,pre,shiftedDescent]
    split_ifs <;> ring
  have hsup := hb L c P S D hLX hS hD hP hsize E F V u v w hE hF hV he hf hd hu hv hw
  obtain ⟨A,hA,ha⟩ := natural_convolution_exceptions L X _ h ht hsup
    (fun k _ => (abs_of_nonneg (hh k).1).symm ▸ (hh k).2)
  refine ⟨A,Nat.le_floor (le_of_mul_le_mul_right (a:=t^2) (hA.trans ?_) (sq_pos_of_pos ht)),?_⟩
  · change B^2*((2*X+1:ℕ):ℝ)*(l^j)^2 ≤ B*t^2
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left hH (sq_nonneg B)).trans
    dsimp only [B,t]
    rw [←Real.rpow_mul_natCast hx₀.le,←Real.rpow_mul_natCast hx₀.le,←Real.rpow_add hx₀,←Real.rpow_add hx₀]
    apply Real.rpow_le_rpow_of_exponent_le hx'
    push_cast
    linarith only [hγ]
  · intro n hn hnA
    obtain ⟨hnI,hn₁,hn₂,hn₆,hnc⟩ := mem_filter.mp hn
    have hcn := ha n (mem_Icc.mp hnI).1 (mem_Icc.mp hnI).2 hnA
    have hconv : convolution (inWindow L X (shiftedDescent E F V u v w c)) h n =
        convolution full h n-convolution avg h n := by
      simp only [convolution,hdiff,sub_mul,sum_sub_distrib]
    rw [hconv] at hcn
    have hlow := (hm' n hn₁ hn₂ hn₆ hnc).1
    change convolution avg h n≤convolution full h n+_
    dsimp only [l] at htmodel
    linarith only [(abs_le.mp hcn).1,htmodel,hlow]

open Finset ErdosStraus.RoughEstimates ErdosStraus.BrunHooley

def primeBand (P Z : ℕ) := FareyBrun.primes Z \ FareyBrun.primes P

def bandSurvival (P Z : ℕ) : ℝ := ∏ p ∈ primeBand P Z, (1-1/(p:ℝ))

private def bandMask (P Z k : ℕ) : ℝ := if ∀ p ∈ primeBand P Z, ¬p∣k then 1 else 0

private theorem band_prime {P Z p : ℕ} (hp : p∈primeBand P Z) : p.Prime ∧ P<p ∧ p≤Z := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  obtain ⟨hI,hpr⟩ := mem_filter.mp ha
  refine ⟨hpr,lt_of_not_ge (fun hh => hb (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le,hh⟩,hpr⟩)),(mem_Icc.mp hI).2⟩

private theorem band_survival_pos (P Z : ℕ) : 0<bandSurvival P Z := by
  apply prod_pos
  intro p hp
  exact sub_pos.mpr ((one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast (band_prime hp).1.one_lt : (1:ℝ)<p)).trans_eq (by norm_num))

private theorem band_split {P Z : ℕ} (hPZ : P≤Z) (k : ℕ) :
    SwitchedArcs.cramer Z k=SwitchedArcs.cramer P k*bandMask P Z k/bandSurvival P Z := by
  have hsub : FareyBrun.primes P ⊆ FareyBrun.primes Z := fun p hp =>
    mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_filter.mp hp).2.two_le,(mem_Icc.mp (mem_filter.mp hp).1).2.trans hPZ⟩,(mem_filter.mp hp).2⟩
  have hprod : bandSurvival P Z*RoughModel.primeSurvival P=RoughModel.primeSurvival Z := by
    simpa only [primeBand,bandSurvival,RoughModel.primeSurvival,one_div] using
      prod_sdiff hsub (f:=fun p : ℕ => 1-(p:ℝ)⁻¹)
  have hiff : (∀ p ∈ FareyBrun.primes Z, ¬p∣k) ↔
      (∀ p ∈ FareyBrun.primes P, ¬p∣k) ∧ (∀ p ∈ primeBand P Z, ¬p∣k) := by
    constructor
    · exact fun h => ⟨fun p hp => h p (hsub hp),fun p hp => h p (mem_sdiff.mp hp).1⟩
    · rintro ⟨ha,hb⟩ p hp
      by_cases hh : p∈FareyBrun.primes P
      · exact ha p hh
      · exact hb p (mem_sdiff.mpr ⟨hp,hh⟩)
  dsimp only [SwitchedArcs.cramer,bandMask]
  rw [←hprod]
  split_ifs <;> first | (exfalso; tauto) | simp [div_eq_mul_inv,mul_comm]

def bandDivisors (P Z j : ℕ) := (smallSubsets (primeBand P Z) j).image (fun s => ∏ p ∈ s, p)

def bandSign (d : ℕ) : ℝ := (-1:ℝ)^d.primeFactors.card

theorem band_divisors_support {P Z j d : ℕ} (hZ : 0<Z) (hd : d∈bandDivisors P Z j) :
    d∈Icc 1 (Z^j) ∧ ∀ p, p.Prime → p∣d → P<p := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
  obtain ⟨hPs,hcard⟩ := mem_filter.mp hs
  have hsub := mem_powerset.mp hPs
  have hprime p (hp : p∈s) := (band_prime (hsub hp)).1
  have hpos : 0<∏ p ∈ s, p := prod_pos (fun p hp => (hprime p hp).pos)
  refine ⟨mem_Icc.mpr ⟨hpos,(prod_le_pow_card s id Z (fun p hp => (band_prime (hsub hp)).2.2)).trans
    (Nat.pow_le_pow_right hZ hcard)⟩,?_⟩
  intro p hp hpd
  have hmem := (Nat.mem_primeFactors_of_ne_zero hpos.ne').mpr ⟨hp,hpd⟩
  rw [Nat.primeFactors_prod hprime] at hmem
  exact (band_prime (hsub hmem)).2.1

private theorem band_inj (P Z j : ℕ) : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p)
    (smallSubsets (primeBand P Z) j : Set (Finset ℕ)) := by
  intro s hs t ht he
  have h (v : Finset ℕ) (hv : v ∈ smallSubsets (primeBand P Z) j) :=
    Nat.primeFactors_prod (fun p hp => (band_prime ((mem_powerset.mp (mem_filter.mp hv).1) hp)).1)
  simpa only [h s hs,h t ht] using congrArg Nat.primeFactors he

private theorem band_weight_expansion (P Z j k : ℕ) :
    CommonModel.progressionWeight (bandDivisors P Z j) bandSign k =
      truncation (primeBand P Z) (fun p => if p∣k then 1 else 0) j := by
  rw [CommonModel.progressionWeight,bandDivisors,sum_image (band_inj ..),truncation_eq_smallSubsets]
  apply sum_congr rfl
  intro s hs
  have hpr p (hp : p∈s) := (band_prime ((mem_powerset.mp (mem_filter.mp hs).1) hp)).1
  have hf := Nat.primeFactors_prod hpr
  by_cases h : (∏ p ∈ s, p)∣k
  · have h₁ : ∀ p ∈ s, p∣k := fun p hp => (dvd_prod_of_mem (fun v : ℕ => v) hp).trans h
    simp [h,bandSign,hf,prod_eq_one (fun p hp => ite_eq_left (h₁ p hp) : ∀ p ∈ s, (if p∣k then (1:ℝ) else 0)=1)]
  · have hn : ∃ p ∈ s, ¬p∣k := by
      by_contra! ha
      apply h
      by_cases hk : k=0
      · simp [hk]
      · have hs' : s⊆k.primeFactors := fun p hp => (Nat.mem_primeFactors_of_ne_zero hk).mpr ⟨hpr p hp,ha p hp⟩
        exact (prod_dvd_prod_of_subset s k.primeFactors id hs').trans (Nat.prod_primeFactors_dvd k)
    obtain ⟨p,hp,hpk⟩ := hn
    have hz : (∏ p ∈ s, if p∣k then (1:ℝ) else 0)=0 := prod_eq_zero hp (ite_eq_right hpk)
    simp only [ite_eq_right h,hz,mul_zero]

private theorem band_mean_expansion (P Z j : ℕ) :
    (∑ d ∈ bandDivisors P Z j, bandSign d/d)=truncation (primeBand P Z) (fun p => 1/(p:ℝ)) j := by
  rw [bandDivisors,sum_image (band_inj ..),truncation_eq_smallSubsets]
  apply sum_congr rfl
  intro s hs
  have hf := Nat.primeFactors_prod (fun p hp => (band_prime ((mem_powerset.mp (mem_filter.mp hs).1) hp)).1)
  simp [bandSign,hf,Nat.cast_prod,div_eq_mul_inv]

private theorem band_sandwich (P Z j k : ℕ) :
    CommonModel.progressionWeight (bandDivisors P Z (2*j+1)) bandSign k≤bandMask P Z k ∧
    bandMask P Z k≤CommonModel.progressionWeight (bandDivisors P Z (2*j)) bandSign k := by
  let w := fun p : ℕ => if p∣k then (1:ℝ) else 0
  have he : (∏ p ∈ primeBand P Z, (1-w p))=bandMask P Z k := by
    by_cases h : ∀ p ∈ primeBand P Z, ¬p∣k
    · exact (prod_eq_one (fun p hp => by simp [w,h p hp])).trans (ite_eq_left h).symm
    · obtain ⟨p,hp,hd⟩ := show ∃ p ∈ primeBand P Z, p∣k by simpa using h
      exact (prod_eq_zero hp (by simp [w,hd])).trans (ite_eq_right h).symm
  have hw p (_ : p∈primeBand P Z) : 0≤w p ∧ w p≤1 := by dsimp [w]; split_ifs <;> norm_num
  have h₁ := (bonferroni (primeBand P Z) w hw (2*j)).1
  have h₂ := (bonferroni (primeBand P Z) w hw (2*j+1)).1
  have hpar : (-1:ℝ)^(2*j)=1 := by rw [pow_mul]; norm_num
  rw [pow_succ,hpar,he] at h₂
  rw [hpar,he] at h₁
  simp only [band_weight_expansion]
  change truncation _ w _≤_ ∧ _≤truncation _ w _
  constructor <;> linarith only [h₁,h₂]

/-- On both shifts the mixed rough model is sandwiched by the same short
two-form model times explicit odd and even middle divisor weights. -/
theorem mixed_cramer_sandwich {P Z : ℕ} (hPZ : P≤Z) (j k t : ℕ) :
    let pair := SwitchedArcs.cramer P k*SwitchedArcs.cramer P t
    let lo := CommonModel.progressionWeight (bandDivisors P Z (2*j+1)) bandSign k
    let hi := CommonModel.progressionWeight (bandDivisors P Z (2*j)) bandSign k
    pair*lo/bandSurvival P Z≤SwitchedArcs.cramer Z k*SwitchedArcs.cramer P t ∧
      SwitchedArcs.cramer Z k*SwitchedArcs.cramer P t≤pair*hi/bandSurvival P Z := by
  dsimp only
  have hp : 0<RoughModel.primeSurvival P := prod_pos (fun p hp => sub_pos.mpr
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (mem_filter.mp hp).2.one_lt : (1:ℝ)<p)))
  have hn (v : ℕ) : 0≤SwitchedArcs.cramer P v := by unfold SwitchedArcs.cramer; split_ifs <;> positivity
  have hs := (band_survival_pos P Z).le
  obtain ⟨hlo,hhi⟩ := band_sandwich P Z j k
  rw [band_split hPZ k]
  have hprod := mul_nonneg (hn k) (hn t)
  have he : SwitchedArcs.cramer P k*bandMask P Z k/bandSurvival P Z*SwitchedArcs.cramer P t =
      (SwitchedArcs.cramer P k*SwitchedArcs.cramer P t)*bandMask P Z k/bandSurvival P Z := by ring
  rw [he]
  exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hprod) hs,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hprod) hs⟩

open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens

def bandMass (P Z : ℕ) : ℝ := ∑ p ∈ primeBand P Z, 1/(p:ℝ)

private theorem inverse_band_bound (P Z : ℕ) :
    (bandSurvival P Z)⁻¹≤Real.exp (2*bandMass P Z) := by
  have hpos p (hp : p∈primeBand P Z) : 0<1-1/(p:ℝ) := primeFactor_pos (band_prime hp).1
  have he : Real.log (bandSurvival P Z) = ∑ p ∈ primeBand P Z, Real.log (1-1/(p:ℝ)) :=
    Real.log_prod (fun p hp => (hpos p hp).ne')
  have hlog p (hp : p∈primeBand P Z) : -Real.log (1-1/(p:ℝ))≤2*(1/(p:ℝ)) := by
    have hpr := (band_prime hp).1
    have h₀ : 0<1/(p:ℝ) := by exact div_pos one_pos (Nat.cast_pos.mpr hpr.pos)
    have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (by exact_mod_cast hpr.two_le : (2:ℝ)≤p)
    have hh := (abs_le.mp (abs_log_one_sub_add_le h₀ h₁)).1
    nlinarith only [hh,mul_nonneg h₀.le (sub_nonneg.mpr h₁)]
  rw [←Real.log_le_iff_le_exp (inv_pos.mpr (band_survival_pos ..)),Real.log_inv,he,←sum_neg_distrib]
  exact (sum_le_sum hlog).trans_eq (mul_sum ..).symm

private theorem signed_mean_error (P Z j : ℕ) :
    let M := (∑ d ∈ bandDivisors P Z j, bandSign d/d)/bandSurvival P Z
    0≤(-1:ℝ)^j*(M-1) ∧ (-1:ℝ)^j*(M-1)≤Real.exp (4*bandMass P Z)/(2:ℝ)^(j+1) := by
  dsimp only
  rw [band_mean_expansion]
  let v := fun p : ℕ => 1/(p:ℝ)
  let A := bandMass P Z
  let s := bandSurvival P Z
  have hs : 0<s := band_survival_pos ..
  have hA : 0≤A := sum_nonneg fun p _ => by positivity
  have hv p (hp : p∈primeBand P Z) : 0≤v p ∧ v p≤1 :=
    ⟨by dsimp [v]; positivity, (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (by exact_mod_cast (band_prime hp).1.pos : (1:ℝ)≤p)).trans_eq (by norm_num)⟩
  have hb := bonferroni (primeBand P Z) v hv j
  have herr := hb.2.trans (elementary_le_sum_pow_div_factorial _ v (fun p hp => (hv p hp).1) _)
  let m := j+1
  have htail : A^m/(m.factorial:ℝ) ≤ Real.exp (2*A)/(2:ℝ)^m := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h := Real.pow_div_factorial_le_exp (2*A) (mul_nonneg (by norm_num : (0:ℝ)≤2) hA) m
    simpa only [mul_pow,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h
  have eq : (-1:ℝ)^j*(truncation (primeBand P Z) v j/s-1)=
      ((-1:ℝ)^j*(truncation (primeBand P Z) v j-s))*s⁻¹ := by field_simp
  change 0≤(-1:ℝ)^j*(truncation _ v j/s-1) ∧ _≤_
  rw [eq]
  refine ⟨mul_nonneg hb.1 (inv_nonneg.mpr hs.le),?_⟩
  calc
    _ ≤ (Real.exp (2*A)/(2:ℝ)^m)*Real.exp (2*A) :=
      mul_le_mul (herr.trans htail) (inverse_band_bound P Z) (inv_nonneg.mpr hs.le) (by positivity)
    _ = _ := by rw [div_mul_eq_mul_div,←Real.exp_add]; congr 2; dsimp only [A]; ring

private theorem band_mass_log_ratio :
    ∃ K : ℝ, 0<K ∧ ∀ x y : ℝ, 2≤x → x≤y →
      bandMass ⌊x⌋₊ ⌊y⌋₊≤Real.log (Real.log y/Real.log x)+K := by
  obtain ⟨C,hC,h⟩ := mertensSecond
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨2*(C/Real.log 2),by positivity,?_⟩
  intro x y hx hxy
  have hx' := Real.log_pos (show 1<x by linarith)
  have hy' := Real.log_pos (show 1<y by linarith)
  have hconst (z : ℝ) (hz : 2≤z) := div_le_div_of_nonneg_left hC.le h₂ (Real.log_le_log (by norm_num) hz)
  have h₁ := (abs_le.mp ((h x hx).trans (hconst x hx))).1
  have h₂' := (abs_le.mp ((h y (hx.trans hxy)).trans (hconst y (hx.trans hxy)))).2
  have eq (n : ℕ) : FareyBrun.primes n=primesUpTo n := by
    ext p
    simp only [FareyBrun.primes,mem_filter,mem_Icc,mem_primesUpTo]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.two_le,h.2⟩,h.1⟩⟩
  have hsub : primesUpTo ⌊x⌋₊ ⊆ primesUpTo ⌊y⌋₊ := fun _ hp =>
    mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp hp).1,(mem_primesUpTo.mp hp).2.trans (Nat.floor_le_floor hxy)⟩
  have he : bandMass ⌊x⌋₊ ⌊y⌋₊=primeReciprocalSum ⌊y⌋₊-primeReciprocalSum ⌊x⌋₊ := by
    simp only [bandMass,primeBand,eq,primeReciprocalSum,sum_sdiff_eq_sub hsub]
  rw [he,Real.log_div hy'.ne' hx'.ne']
  linarith only [h₁,h₂']

/-- A uniform relative bound for the actual signed middle-sieve means at
power cutoffs. The logarithms of X cancel before the Bonferroni rank is chosen. -/
theorem band_mean_power_cutoffs :
    ∃ C : ℝ, 0<C ∧ ∀ (x α η : ℝ), 1≤x → 0<η → η≤α → 2≤x^η → ∀ j : ℕ,
      let P := ⌊x^η⌋₊
      let Z := ⌊x^α⌋₊
      let M := (∑ d ∈ bandDivisors P Z j, bandSign d/d)/bandSurvival P Z
      0≤(-1:ℝ)^j*(M-1) ∧ (-1:ℝ)^j*(M-1)≤C*(α/η)^4/(2:ℝ)^(j+1) := by
  obtain ⟨K,hK,h⟩ := band_mass_log_ratio
  refine ⟨Real.exp (4*K),Real.exp_pos _,?_⟩
  intro x α η hx hη hηα hcut j
  have h₁ : 1<x := lt_of_le_of_ne hx (fun he => by rw [←he,Real.one_rpow] at hcut; norm_num at hcut)
  have hx₀ := zero_lt_one.trans_le hx
  have hl := Real.log_pos h₁
  have ha := hη.trans_le hηα
  have hmass := h _ _ hcut (Real.rpow_le_rpow_of_exponent_le hx hηα)
  rw [Real.log_rpow hx₀,Real.log_rpow hx₀,mul_div_mul_right _ _ hl.ne'] at hmass
  have hb := signed_mean_error ⌊x^η⌋₊ ⌊x^α⌋₊ j
  dsimp only at hb ⊢
  refine ⟨hb.1,hb.2.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
  calc
    _ ≤ Real.exp (4*(Real.log (α/η)+K)) := Real.exp_le_exp.mpr (by linarith only [hmass])
    _ = _ := by
      rw [mul_add,Real.exp_add,mul_comm _ (Real.exp (4*K)),show (4:ℝ)=(4:ℕ) by norm_num,
        Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (div_pos ha hη)]

/-- Both concrete middle divisor weights attain any prescribed relative accuracy
while staying below the level X to the power one third minus alpha.
The two rough cutoffs are X to the powers alpha and alpha to the fourth. -/
theorem band_levels_and_means (ε : ℝ) (hε : 0<ε) :
    ∃ T : ℕ, 9≤T ∧ ∀ x : ℝ, 1≤x →
      let α := 1/(T:ℝ)^2
      let η := α^4
      2≤x^η → ∀ j ∈ ({2*T,2*T+1}:Finset ℕ),
        let P := ⌊x^η⌋₊
        let Z := ⌊x^α⌋₊
        bandDivisors P Z j⊆Icc 1 ⌊x^(1/3-α)⌋₊ ∧
        |(∑ d ∈ bandDivisors P Z j, bandSign d/d)/bandSurvival P Z-1|≤ε := by
  obtain ⟨C,hC,h⟩ := band_mean_power_cutoffs
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 24 (by norm_num : (1:ℝ)<2)
  have htol := hlim.eventually_lt_const (div_pos hε hC)
  obtain ⟨T,hT₀⟩ := Filter.eventually_atTop.mp (htol.and (Filter.eventually_ge_atTop (9:ℕ)))
  obtain ⟨hT,hTlarge⟩ := hT₀ T le_rfl
  refine ⟨T,hTlarge,?_⟩
  intro x hx α η hcut j hj
  have hT' : (9:ℝ)≤T := by exact_mod_cast hTlarge
  have ht : 0<(T:ℝ) := by linarith
  have hα : 0<α := by dsimp [α]; positivity
  have hα₁ : α≤1 := (div_le_one (sq_pos_of_pos ht)).mpr (by nlinarith [sq_nonneg ((T:ℝ)-9)])
  have hη : 0<η := pow_pos hα _
  have hηα : η≤α := by
    change α^4≤α
    simpa only [pow_one] using pow_le_pow_of_le_one hα.le hα₁ (by decide : 1≤4)
  obtain ⟨jlo,jhi⟩ : 2*T≤j ∧ j≤2*T+1 := by
    simp only [mem_insert,mem_singleton] at hj
    omega
  have hcutZ : 0<⌊x^α⌋₊ := Nat.floor_pos.mpr ((by linarith : 1≤x^η).trans
    (Real.rpow_le_rpow_of_exponent_le hx hηα))
  have hlevel : α*(j:ℝ) ≤ 1/3-α := by
    have hj' : (j:ℝ)≤2*T+1 := by exact_mod_cast jhi
    have hle : (j:ℝ)+1≤(T:ℝ)^2/3 := by
      nlinarith [mul_nonneg (show (0:ℝ)≤(T:ℝ)-9 by linarith) (by linarith : (0:ℝ)≤(T:ℝ))]
    change 1/(T:ℝ)^2*j ≤ 1/3-1/(T:ℝ)^2
    field_simp
    nlinarith only [hle]
  constructor
  · intro d hd
    have hdiv := (band_divisors_support hcutZ hd).1
    refine mem_Icc.mpr ⟨(mem_Icc.mp hdiv).1,Nat.le_floor ?_⟩
    calc
      (d:ℝ)≤(⌊x^α⌋₊:ℝ)^j := by exact_mod_cast (mem_Icc.mp hdiv).2
      _ ≤ (x^α)^j := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) j
      _ = x^(α*j) := (Real.rpow_mul_natCast (zero_le_one.trans hx) ..).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx hlevel
  · have hb := h x α η hx hη hηα hcut j
    dsimp only at hb ⊢
    let M := (∑ d ∈ bandDivisors ⌊x^η⌋₊ ⌊x^α⌋₊ j, bandSign d/d)/bandSurvival ⌊x^η⌋₊ ⌊x^α⌋₊
    have he : |M-1|=(-1:ℝ)^j*(M-1) := calc
      _ = |(-1:ℝ)^j*(M-1)| := by simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      _ = _ := abs_of_nonneg hb.1
    change |M-1|≤_
    rw [he]
    apply hb.2.trans
    have hratio : (α/η)^4=(T:ℝ)^24 := by dsimp only [η,α]; field_simp
    rw [hratio]
    have hpow : (2:ℝ)^T≤2^(j+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow).trans
    change (T:ℝ)^24/(2:ℝ)^T<ε/C at hT
    exact (le_of_eq (show C*(T:ℝ)^24/(2:ℝ)^T=((T:ℝ)^24/(2:ℝ)^T)*C by ring)).trans
      ((lt_div_iff₀ hC).mp hT).le

/-- The normalized characteristic function of the primes removed between P
and Z. It multiplies the Cramér weight at the smaller cutoff. -/
def middleRough (P Z k : ℕ) : ℝ := bandMask P Z k/bandSurvival P Z

theorem cramer_split {P Z : ℕ} (hPZ : P≤Z) (k : ℕ) :
    SwitchedArcs.cramer Z k=SwitchedArcs.cramer P k*middleRough P Z k := by
  rw [band_split hPZ]
  dsimp only [middleRough]
  ring

/-- After convolution, the actual normalized roughness condition on either
translate can be removed from any nonnegative product of two short divisor
polynomials. The relative loss is given by the first omitted Bonferroni term. -/
theorem middle_rough_convolution (E F : Finset ℕ) (u v : ℕ → ℝ) (L X c P Z j S D : ℕ)
    (hLX : L≤X) (hP : 0<P) (hZ : 0<Z) (hlevel : Z^(2*j+1)≤D)
    (hE : E⊆Icc 1 S) (hF : F⊆Icc 1 S)
    (he : ∀ e ∈ E, ∀ p, p.Prime → p∣e → p≤P) (hf : ∀ f ∈ F, ∀ p, p.Prime → p∣f → p≤P)
    (hu : ∀ e ∈ E, |u e|≤1) (hv : ∀ e ∈ F, |v e|≤1)
    (h : ℕ → ℝ) {H t : ℝ} (ht : 0<t) (hh : ∀ k,0≤h k ∧ h k≤H)
    (hpos : ∀ k ∈ Ioc L X, 0≤CommonModel.progressionWeight E u k*CommonModel.progressionWeight F v (k+2)) :
    let pre := fun k => CommonModel.progressionWeight E u k*CommonModel.progressionWeight F v (k+2)
    let B := 4*(1+2*Real.pi)*((X.sqrt+1:ℕ):ℝ)*S^2*D+4*(X+1:ℝ)*(harmonic S:ℝ)^2*((harmonic D:ℝ)/P)
    let ε := Real.exp (4*bandMass P Z)/(2:ℝ)^(2*j+1)
    ∃ A : Finset ℕ, (A.card:ℝ)*t^2≤2*B^2*((2*X+1:ℕ):ℝ)*H^2 ∧ ∀ n : ℕ, X≤n → n≤2*X → n∉A →
      |convolution (inWindow L X (fun k => pre k*middleRough P Z (k+c))) h n -
        convolution (inWindow L X pre) h n| ≤ ε*convolution (inWindow L X pre) h n+t/bandSurvival P Z := by
  intro pre B ε
  let V := bandDivisors P Z
  let s := bandSurvival P Z
  let Dens := fun r : ℕ => ∑ d ∈ V r, bandSign d/d
  let G := fun n => convolution (inWindow L X pre) h n
  let M := fun n => convolution (inWindow L X (fun k => pre k*middleRough P Z (k+c))) h n
  let Q := fun r n => convolution (inWindow L X (fun k => pre k*CommonModel.progressionWeight (V r) bandSign (k+c))) h n
  have hs : 0<s := band_survival_pos P Z
  have hwindow k : 0 ≤ inWindow L X pre k := by
    unfold inWindow
    split_ifs with hk
    · exact hpos _ hk
    · exact le_rfl
  have hg n : 0≤G n := sum_nonneg fun y _ => mul_nonneg (hwindow y.1) (hh y.2).1
  have hi (r : ℕ) (hr : r≤2*j+1) : ∃ A : Finset ℕ, (A.card:ℝ)*t^2≤B^2*((2*X+1:ℕ):ℝ)*H^2 ∧
      ∀ n : ℕ, X≤n → n≤2*X → n∉A → |Q r n-Dens r*G n|≤t := by
    have hI : V r⊆Icc 1 D := fun d hd =>
      mem_Icc.mpr ⟨(mem_Icc.mp (band_divisors_support hZ hd).1).1,
        (((mem_Icc.mp (band_divisors_support hZ hd).1).2.trans (Nat.pow_le_pow_right hZ hr)).trans hlevel)⟩
    have hw d (_ : d∈V r) : |bandSign d|≤1 := by simp [bandSign]
    have hB θ := shifted_descent_bound E F (V r) u v bandSign L X c hLX θ hP hE hF hI he hf
      (fun _ hd => (band_divisors_support hZ hd).2) hu hv hw
    obtain ⟨A,hA,ha⟩ := natural_convolution_exceptions L X _ h ht hB
      (fun k _ => (abs_of_nonneg (hh k).1).symm ▸ (hh k).2)
    refine ⟨A,hA,?_⟩
    intro n hn₁ hn₂ hnA
    have hdif (k : ℕ) : inWindow L X (shiftedDescent E F (V r) u v bandSign c) k =
        inWindow L X (fun v => pre v*CommonModel.progressionWeight (V r) bandSign (v+c)) k-
          Dens r*inWindow L X pre k := by
      dsimp only [inWindow,shiftedDescent,pre,Dens]
      split_ifs <;> ring
    simpa only [Q,G,convolution,hdif,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum] using ha n hn₁ hn₂ hnA
  obtain ⟨A,hA,ha⟩ := hi (2*j) (by omega)
  obtain ⟨B',hB',hb⟩ := hi (2*j+1) le_rfl
  refine ⟨A∪B',?_ ,?_⟩
  · have hcard : ((A∪B').card:ℝ)≤A.card+B'.card := by exact_mod_cast card_union_le A B'
    calc
      _ ≤ ((A.card:ℝ)+B'.card)*t^2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ ≤ _ := by nlinarith only [hA,hB']
  · intro n hn₁ hn₂ hAB
    have hlo := abs_le.mp (hb n hn₁ hn₂ (fun h => hAB (mem_union_right _ h)))
    have hhi := abs_le.mp (ha n hn₁ hn₂ (fun h => hAB (mem_union_left _ h)))
    have cmp : Q (2*j+1) n ≤ s*M n ∧ s*M n≤Q (2*j) n := by
      dsimp only [Q,M,convolution]
      rw [mul_sum]
      constructor <;> apply sum_le_sum <;> rintro ⟨k,v⟩ _ <;> by_cases hk : k∈Ioc L X
      · simp only [inWindow,ite_eq_left hk,middleRough]
        have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (band_sandwich P Z j (k+c)).1 (hpos k hk)) (hh v).1
        convert hi using 1 <;> dsimp only [s,pre,V] <;> field_simp [(band_survival_pos P Z).ne']
      · simp only [inWindow,ite_eq_right hk,zero_mul,mul_zero,le_refl]
      · simp only [inWindow,ite_eq_left hk,middleRough]
        have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (band_sandwich P Z j (k+c)).2 (hpos k hk)) (hh v).1
        convert hi using 1 <;> dsimp only [s,pre,V] <;> field_simp [(band_survival_pos P Z).ne']
      · simp only [inWindow,ite_eq_right hk,zero_mul,mul_zero,le_refl]
    have even : (-1:ℝ)^(2*j)=1 := by rw [pow_mul]; norm_num
    have h₁ := (signed_mean_error P Z (2*j)).2
    have h₂ := (signed_mean_error P Z (2*j+1)).2
    change (-1:ℝ)^(2*j)*(Dens (2*j)/s-1)≤ε at h₁
    change (-1:ℝ)^(2*j+1)*(Dens (2*j+1)/s-1)≤_ at h₂
    rw [even,one_mul] at h₁
    rw [pow_succ,even] at h₂
    have hε : Real.exp (4*bandMass P Z)/(2:ℝ)^(2*j+1+1)≤ε :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have hdenL := (le_div_iff₀ hs).mp (by linarith only [h₂,hε] : 1-ε≤Dens (2*j+1)/s)
    have hdenH := (div_le_iff₀ hs).mp (by linarith only [h₁] : Dens (2*j)/s≤1+ε)
    change |M n-G n|≤_
    apply abs_le.mpr
    constructor
    · apply le_of_mul_le_mul_right (a:=s) _ hs
      rw [neg_mul,add_mul,div_mul_cancel₀ _ hs.ne']
      nlinarith only [mul_le_mul_of_nonneg_right hdenL (hg n),cmp.1,hlo.1]
    · apply le_of_mul_le_mul_right (a:=s) _ hs
      rw [add_mul,div_mul_cancel₀ _ hs.ne']
      nlinarith only [mul_le_mul_of_nonneg_right hdenH (hg n),cmp.2,hhi.2]

end ModelDescent

end

end Conjectures.Goldbach.ChenCubicResidueSummands
