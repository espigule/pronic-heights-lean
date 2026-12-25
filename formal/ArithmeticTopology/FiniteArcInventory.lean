import ArithmeticTopology.FiniteArcAlgebra
import ArithmeticTopology.BinarySeparatorArc0
import ArithmeticTopology.BinarySeparatorArc1
import ArithmeticTopology.BinarySeparatorArc2
import ArithmeticTopology.BinarySeparatorArc3
import ArithmeticTopology.BinarySeparatorArc4
import ArithmeticTopology.BinarySeparatorArc5
import ArithmeticTopology.BinarySeparatorArc6
import ArithmeticTopology.BinarySeparatorArc7
import ArithmeticTopology.BinarySeparatorArc8
import ArithmeticTopology.SmallSeparatorBarrier10
import ArithmeticTopology.SmallSeparatorBarrier4
import ArithmeticTopology.SmallSeparatorBarrier5
import ArithmeticTopology.SmallSeparatorBarrier6
import ArithmeticTopology.SmallSeparatorBarrier9
import ArithmeticTopology.SmallSeparatorProper12
import ArithmeticTopology.SmallSeparatorS14
import ArithmeticTopology.SmallSeparatorS15
import ArithmeticTopology.SmallSeparatorS16
import ArithmeticTopology.SmallSeparatorS17
import ArithmeticTopology.BoundedSeparatorB01
import ArithmeticTopology.BoundedSeparatorB02
import ArithmeticTopology.BoundedSeparatorB03
import ArithmeticTopology.BoundedSeparatorB04
import ArithmeticTopology.BoundedSeparatorB05
import ArithmeticTopology.BoundedSeparatorB06
import ArithmeticTopology.BoundedSeparatorB07
import ArithmeticTopology.BoundedSeparatorB08
import ArithmeticTopology.BoundedSeparatorB09
import ArithmeticTopology.BoundedSeparatorB10
import ArithmeticTopology.BoundedSeparatorB11
import ArithmeticTopology.BoundedSeparatorB12
import ArithmeticTopology.BoundedSeparatorB13
import ArithmeticTopology.BoundedSeparatorB14
import ArithmeticTopology.BoundedSeparatorB15
import ArithmeticTopology.BoundedSeparatorB16
import ArithmeticTopology.BoundedSeparatorB17
import ArithmeticTopology.BoundedSeparatorB18
import ArithmeticTopology.BoundedSeparatorB19
import ArithmeticTopology.BoundedSeparatorB20

/-! Verified arc inventory, read directly from the concrete exclusion modules. -/
namespace ArithmeticTopology.FiniteArcInventory
open BoundedEscapeChecker FiniteArcAlgebra
set_option maxHeartbeats 0

def BinarySeparatorArc0_arcs : List Arc := [BinarySeparatorArc0.arc0]
theorem BinarySeparatorArc0_count : BinarySeparatorArc0_arcs.length = 1 := rfl
theorem BinarySeparatorArc0_valid : ∀ arc ∈ BinarySeparatorArc0_arcs, Valid arc := by
  decide +kernel

def BinarySeparatorArc1_arcs : List Arc := [BinarySeparatorArc1.arc0]
theorem BinarySeparatorArc1_count : BinarySeparatorArc1_arcs.length = 1 := rfl
theorem BinarySeparatorArc1_valid : ∀ arc ∈ BinarySeparatorArc1_arcs, Valid arc := by
  decide +kernel

def BinarySeparatorArc2_arcs : List Arc := [BinarySeparatorArc2.arc0]
theorem BinarySeparatorArc2_count : BinarySeparatorArc2_arcs.length = 1 := rfl
theorem BinarySeparatorArc2_valid : ∀ arc ∈ BinarySeparatorArc2_arcs, Valid arc := by
  decide +kernel

def BinarySeparatorArc3_arcs : List Arc := [BinarySeparatorArc3.arc0]
theorem BinarySeparatorArc3_count : BinarySeparatorArc3_arcs.length = 1 := rfl
theorem BinarySeparatorArc3_valid : ∀ arc ∈ BinarySeparatorArc3_arcs, Valid arc := by
  decide +kernel

def BinarySeparatorArc4_arcs : List Arc := [BinarySeparatorArc4.arc0]
theorem BinarySeparatorArc4_count : BinarySeparatorArc4_arcs.length = 1 := rfl
theorem BinarySeparatorArc4_valid : ∀ arc ∈ BinarySeparatorArc4_arcs, Valid arc := by
  decide +kernel

def BinarySeparatorArc5_arcs : List Arc := [BinarySeparatorArc5.arc0]
theorem BinarySeparatorArc5_count : BinarySeparatorArc5_arcs.length = 1 := rfl
theorem BinarySeparatorArc5_valid : ∀ arc ∈ BinarySeparatorArc5_arcs, Valid arc := by
  decide +kernel

def BinarySeparatorArc6_arcs : List Arc := [BinarySeparatorArc6.arc0]
theorem BinarySeparatorArc6_count : BinarySeparatorArc6_arcs.length = 1 := rfl
theorem BinarySeparatorArc6_valid : ∀ arc ∈ BinarySeparatorArc6_arcs, Valid arc := by
  decide +kernel

def BinarySeparatorArc7_arcs : List Arc := [BinarySeparatorArc7.arc0]
theorem BinarySeparatorArc7_count : BinarySeparatorArc7_arcs.length = 1 := rfl
theorem BinarySeparatorArc7_valid : ∀ arc ∈ BinarySeparatorArc7_arcs, Valid arc := by
  decide +kernel

def BinarySeparatorArc8_arcs : List Arc := [BinarySeparatorArc8.arc0]
theorem BinarySeparatorArc8_count : BinarySeparatorArc8_arcs.length = 1 := rfl
theorem BinarySeparatorArc8_valid : ∀ arc ∈ BinarySeparatorArc8_arcs, Valid arc := by
  decide +kernel

def SmallSeparatorBarrier10_arcs : List Arc := [SmallSeparatorBarrier10.arc0, SmallSeparatorBarrier10.arc1, SmallSeparatorBarrier10.arc2]
theorem SmallSeparatorBarrier10_count : SmallSeparatorBarrier10_arcs.length = 3 := rfl
theorem SmallSeparatorBarrier10_valid : ∀ arc ∈ SmallSeparatorBarrier10_arcs, Valid arc := by
  decide +kernel

def SmallSeparatorBarrier4_arcs : List Arc := [SmallSeparatorBarrier4.arc0, SmallSeparatorBarrier4.arc1, SmallSeparatorBarrier4.arc2]
theorem SmallSeparatorBarrier4_count : SmallSeparatorBarrier4_arcs.length = 3 := rfl
theorem SmallSeparatorBarrier4_valid : ∀ arc ∈ SmallSeparatorBarrier4_arcs, Valid arc := by
  decide +kernel

def SmallSeparatorBarrier5_arcs : List Arc := [SmallSeparatorBarrier5.arc0, SmallSeparatorBarrier5.arc1, SmallSeparatorBarrier5.arc2]
theorem SmallSeparatorBarrier5_count : SmallSeparatorBarrier5_arcs.length = 3 := rfl
theorem SmallSeparatorBarrier5_valid : ∀ arc ∈ SmallSeparatorBarrier5_arcs, Valid arc := by
  decide +kernel

def SmallSeparatorBarrier6_arcs : List Arc := [SmallSeparatorBarrier6.arc0, SmallSeparatorBarrier6.arc1, SmallSeparatorBarrier6.arc2]
theorem SmallSeparatorBarrier6_count : SmallSeparatorBarrier6_arcs.length = 3 := rfl
theorem SmallSeparatorBarrier6_valid : ∀ arc ∈ SmallSeparatorBarrier6_arcs, Valid arc := by
  decide +kernel

def SmallSeparatorBarrier9_arcs : List Arc := [SmallSeparatorBarrier9.arc0, SmallSeparatorBarrier9.arc1, SmallSeparatorBarrier9.arc2]
theorem SmallSeparatorBarrier9_count : SmallSeparatorBarrier9_arcs.length = 3 := rfl
theorem SmallSeparatorBarrier9_valid : ∀ arc ∈ SmallSeparatorBarrier9_arcs, Valid arc := by
  decide +kernel

def SmallSeparatorProper12_arcs : List Arc := [SmallSeparatorProper12.arc0, SmallSeparatorProper12.arc1, SmallSeparatorProper12.arc2]
theorem SmallSeparatorProper12_count : SmallSeparatorProper12_arcs.length = 3 := rfl
theorem SmallSeparatorProper12_valid : ∀ arc ∈ SmallSeparatorProper12_arcs, Valid arc := by
  decide +kernel

def SmallSeparatorS14_arcs : List Arc := [SmallSeparatorS14.arc0, SmallSeparatorS14.arc1, SmallSeparatorS14.arc2]
theorem SmallSeparatorS14_count : SmallSeparatorS14_arcs.length = 3 := rfl
theorem SmallSeparatorS14_valid : ∀ arc ∈ SmallSeparatorS14_arcs, Valid arc := by
  decide +kernel

def SmallSeparatorS15_arcs : List Arc := [SmallSeparatorS15.arc0, SmallSeparatorS15.arc1, SmallSeparatorS15.arc2]
theorem SmallSeparatorS15_count : SmallSeparatorS15_arcs.length = 3 := rfl
theorem SmallSeparatorS15_valid : ∀ arc ∈ SmallSeparatorS15_arcs, Valid arc := by
  decide +kernel

def SmallSeparatorS16_arcs : List Arc := [SmallSeparatorS16.arc0, SmallSeparatorS16.arc1, SmallSeparatorS16.arc2]
theorem SmallSeparatorS16_count : SmallSeparatorS16_arcs.length = 3 := rfl
theorem SmallSeparatorS16_valid : ∀ arc ∈ SmallSeparatorS16_arcs, Valid arc := by
  decide +kernel

def SmallSeparatorS17_arcs : List Arc := [SmallSeparatorS17.arc0, SmallSeparatorS17.arc1, SmallSeparatorS17.arc2]
theorem SmallSeparatorS17_count : SmallSeparatorS17_arcs.length = 3 := rfl
theorem SmallSeparatorS17_valid : ∀ arc ∈ SmallSeparatorS17_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB01_arcs : List Arc := [BoundedSeparatorB01.arc0, BoundedSeparatorB01.arc1, BoundedSeparatorB01.arc2]
theorem BoundedSeparatorB01_count : BoundedSeparatorB01_arcs.length = 3 := rfl
theorem BoundedSeparatorB01_valid : ∀ arc ∈ BoundedSeparatorB01_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB02_arcs : List Arc := [BoundedSeparatorB02.arc0, BoundedSeparatorB02.arc1, BoundedSeparatorB02.arc2]
theorem BoundedSeparatorB02_count : BoundedSeparatorB02_arcs.length = 3 := rfl
theorem BoundedSeparatorB02_valid : ∀ arc ∈ BoundedSeparatorB02_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB03_arcs : List Arc := [BoundedSeparatorB03.arc0, BoundedSeparatorB03.arc1, BoundedSeparatorB03.arc2]
theorem BoundedSeparatorB03_count : BoundedSeparatorB03_arcs.length = 3 := rfl
theorem BoundedSeparatorB03_valid : ∀ arc ∈ BoundedSeparatorB03_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB04_arcs : List Arc := [BoundedSeparatorB04.arc0, BoundedSeparatorB04.arc1, BoundedSeparatorB04.arc2]
theorem BoundedSeparatorB04_count : BoundedSeparatorB04_arcs.length = 3 := rfl
theorem BoundedSeparatorB04_valid : ∀ arc ∈ BoundedSeparatorB04_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB05_arcs : List Arc := [BoundedSeparatorB05.arc0, BoundedSeparatorB05.arc1, BoundedSeparatorB05.arc2]
theorem BoundedSeparatorB05_count : BoundedSeparatorB05_arcs.length = 3 := rfl
theorem BoundedSeparatorB05_valid : ∀ arc ∈ BoundedSeparatorB05_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB06_arcs : List Arc := [BoundedSeparatorB06.arc0, BoundedSeparatorB06.arc1, BoundedSeparatorB06.arc2]
theorem BoundedSeparatorB06_count : BoundedSeparatorB06_arcs.length = 3 := rfl
theorem BoundedSeparatorB06_valid : ∀ arc ∈ BoundedSeparatorB06_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB07_arcs : List Arc := [BoundedSeparatorB07.arc0, BoundedSeparatorB07.arc1, BoundedSeparatorB07.arc2]
theorem BoundedSeparatorB07_count : BoundedSeparatorB07_arcs.length = 3 := rfl
theorem BoundedSeparatorB07_valid : ∀ arc ∈ BoundedSeparatorB07_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB08_arcs : List Arc := [BoundedSeparatorB08.arc0, BoundedSeparatorB08.arc1, BoundedSeparatorB08.arc2]
theorem BoundedSeparatorB08_count : BoundedSeparatorB08_arcs.length = 3 := rfl
theorem BoundedSeparatorB08_valid : ∀ arc ∈ BoundedSeparatorB08_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB09_arcs : List Arc := [BoundedSeparatorB09.arc0, BoundedSeparatorB09.arc1, BoundedSeparatorB09.arc2]
theorem BoundedSeparatorB09_count : BoundedSeparatorB09_arcs.length = 3 := rfl
theorem BoundedSeparatorB09_valid : ∀ arc ∈ BoundedSeparatorB09_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB10_arcs : List Arc := [BoundedSeparatorB10.arc0, BoundedSeparatorB10.arc1, BoundedSeparatorB10.arc2]
theorem BoundedSeparatorB10_count : BoundedSeparatorB10_arcs.length = 3 := rfl
theorem BoundedSeparatorB10_valid : ∀ arc ∈ BoundedSeparatorB10_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB11_arcs : List Arc := [BoundedSeparatorB11.arc0, BoundedSeparatorB11.arc1, BoundedSeparatorB11.arc2]
theorem BoundedSeparatorB11_count : BoundedSeparatorB11_arcs.length = 3 := rfl
theorem BoundedSeparatorB11_valid : ∀ arc ∈ BoundedSeparatorB11_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB12_arcs : List Arc := [BoundedSeparatorB12.arc0, BoundedSeparatorB12.arc1, BoundedSeparatorB12.arc2]
theorem BoundedSeparatorB12_count : BoundedSeparatorB12_arcs.length = 3 := rfl
theorem BoundedSeparatorB12_valid : ∀ arc ∈ BoundedSeparatorB12_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB13_arcs : List Arc := [BoundedSeparatorB13.arc0, BoundedSeparatorB13.arc1, BoundedSeparatorB13.arc2]
theorem BoundedSeparatorB13_count : BoundedSeparatorB13_arcs.length = 3 := rfl
theorem BoundedSeparatorB13_valid : ∀ arc ∈ BoundedSeparatorB13_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB14_arcs : List Arc := [BoundedSeparatorB14.arc0, BoundedSeparatorB14.arc1, BoundedSeparatorB14.arc2, BoundedSeparatorB14.arc3]
theorem BoundedSeparatorB14_count : BoundedSeparatorB14_arcs.length = 4 := rfl
theorem BoundedSeparatorB14_valid : ∀ arc ∈ BoundedSeparatorB14_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB15_arcs : List Arc := [BoundedSeparatorB15.arc0, BoundedSeparatorB15.arc1, BoundedSeparatorB15.arc2]
theorem BoundedSeparatorB15_count : BoundedSeparatorB15_arcs.length = 3 := rfl
theorem BoundedSeparatorB15_valid : ∀ arc ∈ BoundedSeparatorB15_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB16_arcs : List Arc := [BoundedSeparatorB16.arc0, BoundedSeparatorB16.arc1, BoundedSeparatorB16.arc2]
theorem BoundedSeparatorB16_count : BoundedSeparatorB16_arcs.length = 3 := rfl
theorem BoundedSeparatorB16_valid : ∀ arc ∈ BoundedSeparatorB16_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB17_arcs : List Arc := [BoundedSeparatorB17.arc0, BoundedSeparatorB17.arc1, BoundedSeparatorB17.arc2]
theorem BoundedSeparatorB17_count : BoundedSeparatorB17_arcs.length = 3 := rfl
theorem BoundedSeparatorB17_valid : ∀ arc ∈ BoundedSeparatorB17_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB18_arcs : List Arc := [BoundedSeparatorB18.arc0, BoundedSeparatorB18.arc1, BoundedSeparatorB18.arc2]
theorem BoundedSeparatorB18_count : BoundedSeparatorB18_arcs.length = 3 := rfl
theorem BoundedSeparatorB18_valid : ∀ arc ∈ BoundedSeparatorB18_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB19_arcs : List Arc := [BoundedSeparatorB19.arc0, BoundedSeparatorB19.arc1, BoundedSeparatorB19.arc2]
theorem BoundedSeparatorB19_count : BoundedSeparatorB19_arcs.length = 3 := rfl
theorem BoundedSeparatorB19_valid : ∀ arc ∈ BoundedSeparatorB19_arcs, Valid arc := by
  decide +kernel

def BoundedSeparatorB20_arcs : List Arc := [BoundedSeparatorB20.arc0, BoundedSeparatorB20.arc1, BoundedSeparatorB20.arc2]
theorem BoundedSeparatorB20_count : BoundedSeparatorB20_arcs.length = 3 := rfl
theorem BoundedSeparatorB20_valid : ∀ arc ∈ BoundedSeparatorB20_arcs, Valid arc := by
  decide +kernel

theorem BinarySeparatorArc0_exterior : ∀ arc ∈ BinarySeparatorArc0_arcs, Exterior arc := by decide +kernel
theorem BinarySeparatorArc0_excluded {arc : Arc} (ha : arc ∈ BinarySeparatorArc0_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 1 := by
  simp only [BinarySeparatorArc0_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  subst arc
  exact BinarySeparatorArc0.arc0_excluded ht.1 ht.2 hx hT

theorem BinarySeparatorArc1_exterior : ∀ arc ∈ BinarySeparatorArc1_arcs, Exterior arc := by decide +kernel
theorem BinarySeparatorArc1_excluded {arc : Arc} (ha : arc ∈ BinarySeparatorArc1_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 1 := by
  simp only [BinarySeparatorArc1_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  subst arc
  exact BinarySeparatorArc1.arc0_excluded ht.1 ht.2 hx hT

theorem BinarySeparatorArc2_exterior : ∀ arc ∈ BinarySeparatorArc2_arcs, Exterior arc := by decide +kernel
theorem BinarySeparatorArc2_excluded {arc : Arc} (ha : arc ∈ BinarySeparatorArc2_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 1 := by
  simp only [BinarySeparatorArc2_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  subst arc
  exact BinarySeparatorArc2.arc0_excluded ht.1 ht.2 hx hT

theorem BinarySeparatorArc3_exterior : ∀ arc ∈ BinarySeparatorArc3_arcs, Exterior arc := by decide +kernel
theorem BinarySeparatorArc3_excluded {arc : Arc} (ha : arc ∈ BinarySeparatorArc3_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 1 := by
  simp only [BinarySeparatorArc3_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  subst arc
  exact BinarySeparatorArc3.arc0_excluded ht.1 ht.2 hx hT

theorem BinarySeparatorArc4_exterior : ∀ arc ∈ BinarySeparatorArc4_arcs, Exterior arc := by decide +kernel
theorem BinarySeparatorArc4_excluded {arc : Arc} (ha : arc ∈ BinarySeparatorArc4_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 1 := by
  simp only [BinarySeparatorArc4_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  subst arc
  exact BinarySeparatorArc4.arc0_excluded ht.1 ht.2 hx hT

theorem BinarySeparatorArc5_exterior : ∀ arc ∈ BinarySeparatorArc5_arcs, Exterior arc := by decide +kernel
theorem BinarySeparatorArc5_excluded {arc : Arc} (ha : arc ∈ BinarySeparatorArc5_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 1 := by
  simp only [BinarySeparatorArc5_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  subst arc
  exact BinarySeparatorArc5.arc0_excluded ht.1 ht.2 hx hT

theorem BinarySeparatorArc6_exterior : ∀ arc ∈ BinarySeparatorArc6_arcs, Exterior arc := by decide +kernel
theorem BinarySeparatorArc6_excluded {arc : Arc} (ha : arc ∈ BinarySeparatorArc6_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 1 := by
  simp only [BinarySeparatorArc6_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  subst arc
  exact BinarySeparatorArc6.arc0_excluded ht.1 ht.2 hx hT

theorem BinarySeparatorArc7_exterior : ∀ arc ∈ BinarySeparatorArc7_arcs, Exterior arc := by decide +kernel
theorem BinarySeparatorArc7_excluded {arc : Arc} (ha : arc ∈ BinarySeparatorArc7_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 1 := by
  simp only [BinarySeparatorArc7_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  subst arc
  exact BinarySeparatorArc7.arc0_excluded ht.1 ht.2 hx hT

theorem BinarySeparatorArc8_exterior : ∀ arc ∈ BinarySeparatorArc8_arcs, Exterior arc := by decide +kernel
theorem BinarySeparatorArc8_excluded {arc : Arc} (ha : arc ∈ BinarySeparatorArc8_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 1 := by
  simp only [BinarySeparatorArc8_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  subst arc
  exact BinarySeparatorArc8.arc0_excluded ht.1 ht.2 hx hT

theorem SmallSeparatorBarrier10_exterior : ∀ arc ∈ SmallSeparatorBarrier10_arcs, Exterior arc := by decide +kernel
theorem SmallSeparatorBarrier10_excluded {arc : Arc} (ha : arc ∈ SmallSeparatorBarrier10_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 9 := by
  simp only [SmallSeparatorBarrier10_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact SmallSeparatorBarrier10.arc0_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorBarrier10.arc1_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorBarrier10.arc2_excluded ht.1 ht.2 hx hT

theorem SmallSeparatorBarrier4_exterior : ∀ arc ∈ SmallSeparatorBarrier4_arcs, Exterior arc := by decide +kernel
theorem SmallSeparatorBarrier4_excluded {arc : Arc} (ha : arc ∈ SmallSeparatorBarrier4_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 3 := by
  simp only [SmallSeparatorBarrier4_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact SmallSeparatorBarrier4.arc0_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorBarrier4.arc1_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorBarrier4.arc2_excluded ht.1 ht.2 hx hT

theorem SmallSeparatorBarrier5_exterior : ∀ arc ∈ SmallSeparatorBarrier5_arcs, Exterior arc := by decide +kernel
theorem SmallSeparatorBarrier5_excluded {arc : Arc} (ha : arc ∈ SmallSeparatorBarrier5_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 4 := by
  simp only [SmallSeparatorBarrier5_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact SmallSeparatorBarrier5.arc0_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorBarrier5.arc1_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorBarrier5.arc2_excluded ht.1 ht.2 hx hT

theorem SmallSeparatorBarrier6_exterior : ∀ arc ∈ SmallSeparatorBarrier6_arcs, Exterior arc := by decide +kernel
theorem SmallSeparatorBarrier6_excluded {arc : Arc} (ha : arc ∈ SmallSeparatorBarrier6_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 5 := by
  simp only [SmallSeparatorBarrier6_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact SmallSeparatorBarrier6.arc0_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorBarrier6.arc1_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorBarrier6.arc2_excluded ht.1 ht.2 hx hT

theorem SmallSeparatorBarrier9_exterior : ∀ arc ∈ SmallSeparatorBarrier9_arcs, Exterior arc := by decide +kernel
theorem SmallSeparatorBarrier9_excluded {arc : Arc} (ha : arc ∈ SmallSeparatorBarrier9_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 8 := by
  simp only [SmallSeparatorBarrier9_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact SmallSeparatorBarrier9.arc0_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorBarrier9.arc1_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorBarrier9.arc2_excluded ht.1 ht.2 hx hT

theorem SmallSeparatorProper12_exterior : ∀ arc ∈ SmallSeparatorProper12_arcs, Exterior arc := by decide +kernel
theorem SmallSeparatorProper12_excluded {arc : Arc} (ha : arc ∈ SmallSeparatorProper12_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 11 := by
  simp only [SmallSeparatorProper12_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact SmallSeparatorProper12.arc0_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorProper12.arc1_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorProper12.arc2_excluded ht.1 ht.2 hx hT

theorem SmallSeparatorS14_exterior : ∀ arc ∈ SmallSeparatorS14_arcs, Exterior arc := by decide +kernel
theorem SmallSeparatorS14_excluded {arc : Arc} (ha : arc ∈ SmallSeparatorS14_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 13 := by
  simp only [SmallSeparatorS14_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact SmallSeparatorS14.arc0_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorS14.arc1_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorS14.arc2_excluded ht.1 ht.2 hx hT

theorem SmallSeparatorS15_exterior : ∀ arc ∈ SmallSeparatorS15_arcs, Exterior arc := by decide +kernel
theorem SmallSeparatorS15_excluded {arc : Arc} (ha : arc ∈ SmallSeparatorS15_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 14 := by
  simp only [SmallSeparatorS15_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact SmallSeparatorS15.arc0_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorS15.arc1_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorS15.arc2_excluded ht.1 ht.2 hx hT

theorem SmallSeparatorS16_exterior : ∀ arc ∈ SmallSeparatorS16_arcs, Exterior arc := by decide +kernel
theorem SmallSeparatorS16_excluded {arc : Arc} (ha : arc ∈ SmallSeparatorS16_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 15 := by
  simp only [SmallSeparatorS16_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact SmallSeparatorS16.arc0_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorS16.arc1_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorS16.arc2_excluded ht.1 ht.2 hx hT

theorem SmallSeparatorS17_exterior : ∀ arc ∈ SmallSeparatorS17_arcs, Exterior arc := by decide +kernel
theorem SmallSeparatorS17_excluded {arc : Arc} (ha : arc ∈ SmallSeparatorS17_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 16 := by
  simp only [SmallSeparatorS17_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact SmallSeparatorS17.arc0_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorS17.arc1_excluded ht.1 ht.2 hx hT
  · exact SmallSeparatorS17.arc2_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB01_exterior : ∀ arc ∈ BoundedSeparatorB01_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB01_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB01_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 23 := by
  simp only [BoundedSeparatorB01_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact BoundedSeparatorB01.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB01.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB01.arc2_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB02_exterior : ∀ arc ∈ BoundedSeparatorB02_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB02_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB02_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 25 := by
  simp only [BoundedSeparatorB02_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact BoundedSeparatorB02.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB02.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB02.arc2_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB03_exterior : ∀ arc ∈ BoundedSeparatorB03_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB03_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB03_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 35 := by
  simp only [BoundedSeparatorB03_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact BoundedSeparatorB03.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB03.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB03.arc2_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB04_exterior : ∀ arc ∈ BoundedSeparatorB04_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB04_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB04_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 36 := by
  simp only [BoundedSeparatorB04_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact BoundedSeparatorB04.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB04.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB04.arc2_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB05_exterior : ∀ arc ∈ BoundedSeparatorB05_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB05_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB05_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 49 := by
  simp only [BoundedSeparatorB05_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact BoundedSeparatorB05.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB05.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB05.arc2_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB06_exterior : ∀ arc ∈ BoundedSeparatorB06_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB06_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB06_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 64 := by
  simp only [BoundedSeparatorB06_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact BoundedSeparatorB06.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB06.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB06.arc2_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB07_exterior : ∀ arc ∈ BoundedSeparatorB07_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB07_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB07_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 81 := by
  simp only [BoundedSeparatorB07_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact BoundedSeparatorB07.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB07.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB07.arc2_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB08_exterior : ∀ arc ∈ BoundedSeparatorB08_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB08_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB08_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 98 := by
  simp only [BoundedSeparatorB08_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact BoundedSeparatorB08.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB08.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB08.arc2_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB09_exterior : ∀ arc ∈ BoundedSeparatorB09_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB09_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB09_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 100 := by
  simp only [BoundedSeparatorB09_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact BoundedSeparatorB09.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB09.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB09.arc2_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB10_exterior : ∀ arc ∈ BoundedSeparatorB10_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB10_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB10_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 121 := by
  simp only [BoundedSeparatorB10_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact BoundedSeparatorB10.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB10.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB10.arc2_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB11_exterior : ∀ arc ∈ BoundedSeparatorB11_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB11_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB11_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 144 := by
  simp only [BoundedSeparatorB11_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact BoundedSeparatorB11.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB11.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB11.arc2_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB12_exterior : ∀ arc ∈ BoundedSeparatorB12_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB12_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB12_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 169 := by
  simp only [BoundedSeparatorB12_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact BoundedSeparatorB12.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB12.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB12.arc2_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB13_exterior : ∀ arc ∈ BoundedSeparatorB13_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB13_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB13_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 196 := by
  simp only [BoundedSeparatorB13_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact BoundedSeparatorB13.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB13.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB13.arc2_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB14_exterior : ∀ arc ∈ BoundedSeparatorB14_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB14_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB14_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 225 := by
  simp only [BoundedSeparatorB14_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact BoundedSeparatorB14.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB14.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB14.arc2_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB14.arc3_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB15_exterior : ∀ arc ∈ BoundedSeparatorB15_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB15_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB15_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 256 := by
  simp only [BoundedSeparatorB15_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact BoundedSeparatorB15.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB15.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB15.arc2_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB16_exterior : ∀ arc ∈ BoundedSeparatorB16_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB16_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB16_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 289 := by
  simp only [BoundedSeparatorB16_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact BoundedSeparatorB16.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB16.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB16.arc2_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB17_exterior : ∀ arc ∈ BoundedSeparatorB17_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB17_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB17_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 324 := by
  simp only [BoundedSeparatorB17_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact BoundedSeparatorB17.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB17.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB17.arc2_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB18_exterior : ∀ arc ∈ BoundedSeparatorB18_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB18_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB18_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 361 := by
  simp only [BoundedSeparatorB18_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact BoundedSeparatorB18.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB18.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB18.arc2_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB19_exterior : ∀ arc ∈ BoundedSeparatorB19_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB19_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB19_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 400 := by
  simp only [BoundedSeparatorB19_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact BoundedSeparatorB19.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB19.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB19.arc2_excluded ht.1 ht.2 hx hT

theorem BoundedSeparatorB20_exterior : ∀ arc ∈ BoundedSeparatorB20_arcs, Exterior arc := by decide +kernel
theorem BoundedSeparatorB20_excluded {arc : Arc} (ha : arc ∈ BoundedSeparatorB20_arcs) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) :
    z ∉ coreClosure 441 := by
  simp only [BoundedSeparatorB20_arcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact BoundedSeparatorB20.arc0_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB20.arc1_excluded ht.1 ht.2 hx hT
  · exact BoundedSeparatorB20.arc2_excluded ht.1 ht.2 hx hT

def binaryArcs : List Arc := [BinarySeparatorArc0.arc0, BinarySeparatorArc1.arc0, BinarySeparatorArc2.arc0, BinarySeparatorArc3.arc0, BinarySeparatorArc4.arc0, BinarySeparatorArc5.arc0, BinarySeparatorArc6.arc0, BinarySeparatorArc7.arc0, BinarySeparatorArc8.arc0]
theorem binary_count : binaryArcs.length=9 := rfl
theorem binary_valid : ∀arc∈binaryArcs, Valid arc := by decide +kernel
theorem binary_exterior : ∀arc∈binaryArcs, Exterior arc := by decide +kernel
theorem binary_excluded {arc : Arc} (ha : arc∈binaryArcs) {t : ℝ} (ht : t∈Set.Icc 0 1) {z : ℂ} (hx : z.re=arcX arc t) (hT : z.im^2=arcT arc t) : z∉coreClosure 1 := by
  simp only [binaryArcs,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BinarySeparatorArc0.arc0_excluded ht.1 ht.2 hx hT
  · exact BinarySeparatorArc1.arc0_excluded ht.1 ht.2 hx hT
  · exact BinarySeparatorArc2.arc0_excluded ht.1 ht.2 hx hT
  · exact BinarySeparatorArc3.arc0_excluded ht.1 ht.2 hx hT
  · exact BinarySeparatorArc4.arc0_excluded ht.1 ht.2 hx hT
  · exact BinarySeparatorArc5.arc0_excluded ht.1 ht.2 hx hT
  · exact BinarySeparatorArc6.arc0_excluded ht.1 ht.2 hx hT
  · exact BinarySeparatorArc7.arc0_excluded ht.1 ht.2 hx hT
  · exact BinarySeparatorArc8.arc0_excluded ht.1 ht.2 hx hT

def boundedFamilies : List (List Arc) := [BoundedSeparatorB01_arcs, BoundedSeparatorB02_arcs, BoundedSeparatorB03_arcs, BoundedSeparatorB04_arcs, BoundedSeparatorB05_arcs, BoundedSeparatorB06_arcs, BoundedSeparatorB07_arcs, BoundedSeparatorB08_arcs, BoundedSeparatorB09_arcs, BoundedSeparatorB10_arcs, BoundedSeparatorB11_arcs, BoundedSeparatorB12_arcs, BoundedSeparatorB13_arcs, BoundedSeparatorB14_arcs, BoundedSeparatorB15_arcs, BoundedSeparatorB16_arcs, BoundedSeparatorB17_arcs, BoundedSeparatorB18_arcs, BoundedSeparatorB19_arcs, BoundedSeparatorB20_arcs]
theorem bounded_family_count : ∀arcs∈boundedFamilies, arcs.length≤4 := by decide +kernel

end ArithmeticTopology.FiniteArcInventory
