import ArithmeticTopology.ShortWordModel

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ArithmeticTopology.Jq2Margins
open CentralWords ShortWordMargins

def order0 (k : ℤ) : ℤ := 44+4*k
def wordR0C0 (k : ℤ) : List ℤ := [87 + 8*k, (-1850) + (-344)*k + (-16)*k^2, (-1805) + (-340)*k + (-16)*k^2, (-1892) + (-348)*k + (-16)*k^2]
def lowerR0C0 (_q : ℝ) : ℝ := (-3/4:ℝ)
def upperR0C0 (q : ℝ) : ℝ := (-1)/q^1 + (1/8:ℝ)
def coordR0C0 (k t : ℝ) : ℝ :=
  let q := 44+4*k
  q-1/(2*q)-(lowerR0C0 q+(upperR0C0 q-lowerR0C0 q)*t)/q^3
def numeratorR0C0 (k t : ℝ) : ℝ := 1318989320 + (-300)*t + 599602456*k + (-28)*k*t + 109027072*k^2 + 9912064*k^3 + 450560*k^4 + 8192*k^5
theorem coordR0C0_fraction {k : ℝ} (hq : 44+4*k ≠ 0) (t : ℝ) :
  coordR0C0 k t = numeratorR0C0 k t/(8*(44+4*k)^4) := by
  unfold coordR0C0 lowerR0C0 upperR0C0 numeratorR0C0
  field_simp [hq]
  ring

def wordR0C1 (k : ℤ) : List ℤ := [87 + 8*k, (-1850) + (-344)*k + (-16)*k^2, (-1806) + (-340)*k + (-16)*k^2, (-1806) + (-340)*k + (-16)*k^2]
def lowerR0C1 (q : ℝ) : ℝ := (3/4:ℝ)/q^1 + (1/8:ℝ)
def upperR0C1 (_q : ℝ) : ℝ := (3/4:ℝ)
def coordR0C1 (k t : ℝ) : ℝ :=
  let q := 44+4*k
  q-1/(2*q)-(lowerR0C1 q+(upperR0C1 q-lowerR0C1 q)*t)/q^3
def numeratorR0C1 (k t : ℝ) : ℝ := 1318989006 + (-214)*t + 599602428*k + (-20)*k*t + 109027072*k^2 + 9912064*k^3 + 450560*k^4 + 8192*k^5
theorem coordR0C1_fraction {k : ℝ} (hq : 44+4*k ≠ 0) (t : ℝ) :
  coordR0C1 k t = numeratorR0C1 k t/(8*(44+4*k)^4) := by
  unfold coordR0C1 lowerR0C1 upperR0C1 numeratorR0C1
  field_simp [hq]
  ring

def wordR0C2 (k : ℤ) : List ℤ := [87 + 8*k, (-1850) + (-344)*k + (-16)*k^2, (-1805) + (-340)*k + (-16)*k^2, (-1892) + (-348)*k + (-16)*k^2, (-53) + (-5)*k]
def lowerR0C2 (q : ℝ) : ℝ := (-1)/q^1 + (1/8:ℝ)
def upperR0C2 (q : ℝ) : ℝ := (-1/2:ℝ)/q^1 + (1/8:ℝ)
def coordR0C2 (k t : ℝ) : ℝ :=
  let q := 44+4*k
  q-1/(2*q)-(lowerR0C2 q+(upperR0C2 q-lowerR0C2 q)*t)/q^3
def numeratorR0C2 (k t : ℝ) : ℝ := 1318989020 + (-4)*t + 599602428*k + 109027072*k^2 + 9912064*k^3 + 450560*k^4 + 8192*k^5
theorem coordR0C2_fraction {k : ℝ} (hq : 44+4*k ≠ 0) (t : ℝ) :
  coordR0C2 k t = numeratorR0C2 k t/(8*(44+4*k)^4) := by
  unfold coordR0C2 lowerR0C2 upperR0C2 numeratorR0C2
  field_simp [hq]
  ring

def wordR0C3 (k : ℤ) : List ℤ := [87 + 8*k, (-1850) + (-344)*k + (-16)*k^2, (-1805) + (-340)*k + (-16)*k^2, (-1892) + (-348)*k + (-16)*k^2, (-54) + (-5)*k]
def lowerR0C3 (q : ℝ) : ℝ := (-1/2:ℝ)/q^1 + (1/8:ℝ)
def upperR0C3 (q : ℝ) : ℝ := (-1/2:ℝ)/q^2 + (1/8:ℝ)
def coordR0C3 (k t : ℝ) : ℝ :=
  let q := 44+4*k
  q-1/(2*q)-(lowerR0C3 q+(upperR0C3 q-lowerR0C3 q)*t)/q^3
def numeratorR0C3 (k t : ℝ) : ℝ := 58035516704 + (-172)*t + 31658462896*k + (-16)*k*t + 7195600880*k^2 + 872239104*k^3 + 59472896*k^4 + 2162688*k^5 + 32768*k^6
theorem coordR0C3_fraction {k : ℝ} (hq : 44+4*k ≠ 0) (t : ℝ) :
  coordR0C3 k t = numeratorR0C3 k t/(8*(44+4*k)^5) := by
  unfold coordR0C3 lowerR0C3 upperR0C3 numeratorR0C3
  field_simp [hq]
  ring

def wordR0C4 (k : ℤ) : List ℤ := [87 + 8*k, (-1850) + (-344)*k + (-16)*k^2, (-1806) + (-340)*k + (-16)*k^2, (-1806) + (-340)*k + (-16)*k^2, (-1817) + (-341)*k + (-16)*k^2]
def lowerR0C4 (q : ℝ) : ℝ := (3/4:ℝ)/q^2 + (1/8:ℝ)
def upperR0C4 (q : ℝ) : ℝ := (3/4:ℝ)/q^1 + (1/8:ℝ)
def coordR0C4 (k t : ℝ) : ℝ :=
  let q := 44+4*k
  q-1/(2*q)-(lowerR0C4 q+(upperR0C4 q-lowerR0C4 q)*t)/q^3
def numeratorR0C4 (k t : ℝ) : ℝ := 58035516522 + (-258)*t + 31658462880*k + (-24)*k*t + 7195600880*k^2 + 872239104*k^3 + 59472896*k^4 + 2162688*k^5 + 32768*k^6
theorem coordR0C4_fraction {k : ℝ} (hq : 44+4*k ≠ 0) (t : ℝ) :
  coordR0C4 k t = numeratorR0C4 k t/(8*(44+4*k)^5) := by
  unfold coordR0C4 lowerR0C4 upperR0C4 numeratorR0C4
  field_simp [hq]
  ring

def wordR0C5 (k : ℤ) : List ℤ := [87 + 8*k, (-1850) + (-344)*k + (-16)*k^2, (-1805) + (-340)*k + (-16)*k^2, (-1892) + (-348)*k + (-16)*k^2, (-54) + (-5)*k, 1839 + 343*k + 16*k^2]
def lowerR0C5 (q : ℝ) : ℝ := (-1/2:ℝ)/q^2 + (1/8:ℝ)
def upperR0C5 (q : ℝ) : ℝ := (1/64:ℝ)/q^2 + (1/8:ℝ)
def coordR0C5 (k t : ℝ) : ℝ :=
  let q := 44+4*k
  q-1/(2*q)-(lowerR0C5 q+(upperR0C5 q-lowerR0C5 q)*t)/q^3
def numeratorR0C5 (k t : ℝ) : ℝ := 464284132256 + (-33)*t + 253267703040*k + 57564807040*k^2 + 6977912832*k^3 + 475783168*k^4 + 17301504*k^5 + 262144*k^6
theorem coordR0C5_fraction {k : ℝ} (hq : 44+4*k ≠ 0) (t : ℝ) :
  coordR0C5 k t = numeratorR0C5 k t/(64*(44+4*k)^5) := by
  unfold coordR0C5 lowerR0C5 upperR0C5 numeratorR0C5
  field_simp [hq]
  ring

def wordR0C6 (k : ℤ) : List ℤ := [87 + 8*k, (-1850) + (-344)*k + (-16)*k^2, (-1805) + (-340)*k + (-16)*k^2, (-1892) + (-348)*k + (-16)*k^2, (-54) + (-5)*k, 1838 + 343*k + 16*k^2]
def lowerR0C6 (q : ℝ) : ℝ := (1/64:ℝ)/q^2 + (1/8:ℝ)
def upperR0C6 (q : ℝ) : ℝ := (1/2:ℝ)/q^2 + (1/8:ℝ)
def coordR0C6 (k t : ℝ) : ℝ :=
  let q := 44+4*k
  q-1/(2*q)-(lowerR0C6 q+(upperR0C6 q-lowerR0C6 q)*t)/q^3
def numeratorR0C6 (k t : ℝ) : ℝ := 464284132223 + (-31)*t + 253267703040*k + 57564807040*k^2 + 6977912832*k^3 + 475783168*k^4 + 17301504*k^5 + 262144*k^6
theorem coordR0C6_fraction {k : ℝ} (hq : 44+4*k ≠ 0) (t : ℝ) :
  coordR0C6 k t = numeratorR0C6 k t/(64*(44+4*k)^5) := by
  unfold coordR0C6 lowerR0C6 upperR0C6 numeratorR0C6
  field_simp [hq]
  ring

def wordR0C7 (k : ℤ) : List ℤ := [87 + 8*k, (-1850) + (-344)*k + (-16)*k^2, (-1806) + (-340)*k + (-16)*k^2, (-1806) + (-340)*k + (-16)*k^2, (-1817) + (-341)*k + (-16)*k^2, (-1817) + (-341)*k + (-16)*k^2]
def lowerR0C7 (q : ℝ) : ℝ := (1/2:ℝ)/q^2 + (1/8:ℝ)
def upperR0C7 (q : ℝ) : ℝ := (3/4:ℝ)/q^2 + (1/8:ℝ)
def coordR0C7 (k t : ℝ) : ℝ :=
  let q := 44+4*k
  q-1/(2*q)-(lowerR0C7 q+(upperR0C7 q-lowerR0C7 q)*t)/q^3
def numeratorR0C7 (k t : ℝ) : ℝ := 58035516524 + (-2)*t + 31658462880*k + 7195600880*k^2 + 872239104*k^3 + 59472896*k^4 + 2162688*k^5 + 32768*k^6
theorem coordR0C7_fraction {k : ℝ} (hq : 44+4*k ≠ 0) (t : ℝ) :
  coordR0C7 k t = numeratorR0C7 k t/(8*(44+4*k)^5) := by
  unfold coordR0C7 lowerR0C7 upperR0C7 numeratorR0C7
  field_simp [hq]
  ring

def order1 (k : ℤ) : ℤ := 45+4*k
def wordR1C0 (k : ℤ) : List ℤ := [89 + 8*k, (-1937) + (-352)*k + (-16)*k^2, (-1891) + (-348)*k + (-16)*k^2, (-1980) + (-356)*k + (-16)*k^2]
def lowerR1C0 (_q : ℝ) : ℝ := (-3/4:ℝ)
def upperR1C0 (q : ℝ) : ℝ := (-1)/q^1 + (1/8:ℝ)
def coordR1C0 (k t : ℝ) : ℝ :=
  let q := 45+4*k
  q-1/(2*q)-(lowerR1C0 q+(upperR1C0 q-lowerR1C0 q)*t)/q^3
def numeratorR1C0 (k t : ℝ) : ℝ := 1475860770 + (-307)*t + 656002824*k + (-28)*k*t + 116631360*k^2 + 10367744*k^3 + 460800*k^4 + 8192*k^5
theorem coordR1C0_fraction {k : ℝ} (hq : 45+4*k ≠ 0) (t : ℝ) :
  coordR1C0 k t = numeratorR1C0 k t/(8*(45+4*k)^4) := by
  unfold coordR1C0 lowerR1C0 upperR1C0 numeratorR1C0
  field_simp [hq]
  ring

def wordR1C1 (k : ℤ) : List ℤ := [89 + 8*k, (-1937) + (-352)*k + (-16)*k^2, (-1892) + (-348)*k + (-16)*k^2, (-1892) + (-348)*k + (-16)*k^2]
def lowerR1C1 (q : ℝ) : ℝ := (3/4:ℝ)/q^1 + (1/8:ℝ)
def upperR1C1 (_q : ℝ) : ℝ := (3/4:ℝ)
def coordR1C1 (k t : ℝ) : ℝ :=
  let q := 45+4*k
  q-1/(2*q)-(lowerR1C1 q+(upperR1C1 q-lowerR1C1 q)*t)/q^3
def numeratorR1C1 (k t : ℝ) : ℝ := 1475860449 + (-219)*t + 656002796*k + (-20)*k*t + 116631360*k^2 + 10367744*k^3 + 460800*k^4 + 8192*k^5
theorem coordR1C1_fraction {k : ℝ} (hq : 45+4*k ≠ 0) (t : ℝ) :
  coordR1C1 k t = numeratorR1C1 k t/(8*(45+4*k)^4) := by
  unfold coordR1C1 lowerR1C1 upperR1C1 numeratorR1C1
  field_simp [hq]
  ring

def wordR1C2 (k : ℤ) : List ℤ := [89 + 8*k, (-1937) + (-352)*k + (-16)*k^2, (-1891) + (-348)*k + (-16)*k^2, (-1980) + (-356)*k + (-16)*k^2, (-54) + (-5)*k]
def lowerR1C2 (q : ℝ) : ℝ := (-1)/q^1 + (1/8:ℝ)
def upperR1C2 (q : ℝ) : ℝ := (-3/4:ℝ)/q^1 + (1/8:ℝ)
def coordR1C2 (k t : ℝ) : ℝ :=
  let q := 45+4*k
  q-1/(2*q)-(lowerR1C2 q+(upperR1C2 q-lowerR1C2 q)*t)/q^3
def numeratorR1C2 (k t : ℝ) : ℝ := 1475860463 + (-2)*t + 656002796*k + 116631360*k^2 + 10367744*k^3 + 460800*k^4 + 8192*k^5
theorem coordR1C2_fraction {k : ℝ} (hq : 45+4*k ≠ 0) (t : ℝ) :
  coordR1C2 k t = numeratorR1C2 k t/(8*(45+4*k)^4) := by
  unfold coordR1C2 lowerR1C2 upperR1C2 numeratorR1C2
  field_simp [hq]
  ring

def wordR1C3 (k : ℤ) : List ℤ := [89 + 8*k, (-1937) + (-352)*k + (-16)*k^2, (-1891) + (-348)*k + (-16)*k^2, (-1980) + (-356)*k + (-16)*k^2, (-55) + (-5)*k]
def lowerR1C3 (q : ℝ) : ℝ := (-3/4:ℝ)/q^1 + (1/8:ℝ)
def upperR1C3 (q : ℝ) : ℝ := (-1/3:ℝ)/q^2 + (-1/8:ℝ)/q^1 + (1/8:ℝ)
def coordR1C3 (k t : ℝ) : ℝ :=
  let q := 45+4*k
  q-1/(2*q)-(lowerR1C3 q+(upperR1C3 q-lowerR1C3 q)*t)/q^3
def numeratorR1C3 (k t : ℝ) : ℝ := 199241162235 + (-667)*t + 106270702992*k + (-60)*k*t + 23617267152*k^2 + 2799221760*k^3 + 186620928*k^4 + 6635520*k^5 + 98304*k^6
theorem coordR1C3_fraction {k : ℝ} (hq : 45+4*k ≠ 0) (t : ℝ) :
  coordR1C3 k t = numeratorR1C3 k t/(24*(45+4*k)^5) := by
  unfold coordR1C3 lowerR1C3 upperR1C3 numeratorR1C3
  field_simp [hq]
  ring

def wordR1C4 (k : ℤ) : List ℤ := [89 + 8*k, (-1937) + (-352)*k + (-16)*k^2, (-1892) + (-348)*k + (-16)*k^2, (-1892) + (-348)*k + (-16)*k^2, (-1903) + (-349)*k + (-16)*k^2]
def lowerR1C4 (q : ℝ) : ℝ := (5/6:ℝ)/q^2 + (-1/8:ℝ)/q^1 + (1/8:ℝ)
def upperR1C4 (q : ℝ) : ℝ := (1/2:ℝ)/q^1 + (1/8:ℝ)
def coordR1C4 (k t : ℝ) : ℝ :=
  let q := 45+4*k
  q-1/(2*q)-(lowerR1C4 q+(upperR1C4 q-lowerR1C4 q)*t)/q^3
def numeratorR1C4 (k t : ℝ) : ℝ := 199241161540 + (-655)*t + 106270702932*k + (-60)*k*t + 23617267152*k^2 + 2799221760*k^3 + 186620928*k^4 + 6635520*k^5 + 98304*k^6
theorem coordR1C4_fraction {k : ℝ} (hq : 45+4*k ≠ 0) (t : ℝ) :
  coordR1C4 k t = numeratorR1C4 k t/(24*(45+4*k)^5) := by
  unfold coordR1C4 lowerR1C4 upperR1C4 numeratorR1C4
  field_simp [hq]
  ring

def wordR1C5 (k : ℤ) : List ℤ := [89 + 8*k, (-1937) + (-352)*k + (-16)*k^2, (-1892) + (-348)*k + (-16)*k^2, (-1892) + (-348)*k + (-16)*k^2, (-1904) + (-349)*k + (-16)*k^2]
def lowerR1C5 (q : ℝ) : ℝ := (1/2:ℝ)/q^1 + (1/8:ℝ)
def upperR1C5 (q : ℝ) : ℝ := (3/4:ℝ)/q^1 + (1/8:ℝ)
def coordR1C5 (k t : ℝ) : ℝ :=
  let q := 45+4*k
  q-1/(2*q)-(lowerR1C5 q+(upperR1C5 q-lowerR1C5 q)*t)/q^3
def numeratorR1C5 (k t : ℝ) : ℝ := 1475860451 + (-2)*t + 656002796*k + 116631360*k^2 + 10367744*k^3 + 460800*k^4 + 8192*k^5
theorem coordR1C5_fraction {k : ℝ} (hq : 45+4*k ≠ 0) (t : ℝ) :
  coordR1C5 k t = numeratorR1C5 k t/(8*(45+4*k)^4) := by
  unfold coordR1C5 lowerR1C5 upperR1C5 numeratorR1C5
  field_simp [hq]
  ring

def wordR1C6 (k : ℤ) : List ℤ := [89 + 8*k, (-1937) + (-352)*k + (-16)*k^2, (-1891) + (-348)*k + (-16)*k^2, (-1980) + (-356)*k + (-16)*k^2, (-55) + (-5)*k, 1914 + 350*k + 16*k^2]
def lowerR1C6 (q : ℝ) : ℝ := (-1/3:ℝ)/q^2 + (-1/8:ℝ)/q^1 + (1/8:ℝ)
def upperR1C6 (q : ℝ) : ℝ := (1/4:ℝ)/q^2 + (-1/8:ℝ)/q^1 + (1/8:ℝ)
def coordR1C6 (k t : ℝ) : ℝ :=
  let q := 45+4*k
  q-1/(2*q)-(lowerR1C6 q+(upperR1C6 q-lowerR1C6 q)*t)/q^3
def numeratorR1C6 (k t : ℝ) : ℝ := 199241161568 + (-14)*t + 106270702932*k + 23617267152*k^2 + 2799221760*k^3 + 186620928*k^4 + 6635520*k^5 + 98304*k^6
theorem coordR1C6_fraction {k : ℝ} (hq : 45+4*k ≠ 0) (t : ℝ) :
  coordR1C6 k t = numeratorR1C6 k t/(24*(45+4*k)^5) := by
  unfold coordR1C6 lowerR1C6 upperR1C6 numeratorR1C6
  field_simp [hq]
  ring

def wordR1C7 (k : ℤ) : List ℤ := [89 + 8*k, (-1937) + (-352)*k + (-16)*k^2, (-1892) + (-348)*k + (-16)*k^2, (-1892) + (-348)*k + (-16)*k^2, (-1903) + (-349)*k + (-16)*k^2, (-1914) + (-350)*k + (-16)*k^2]
def lowerR1C7 (q : ℝ) : ℝ := (1/4:ℝ)/q^2 + (-1/8:ℝ)/q^1 + (1/8:ℝ)
def upperR1C7 (q : ℝ) : ℝ := (1/2:ℝ)/q^2 + (-1/8:ℝ)/q^1 + (1/8:ℝ)
def coordR1C7 (k t : ℝ) : ℝ :=
  let q := 45+4*k
  q-1/(2*q)-(lowerR1C7 q+(upperR1C7 q-lowerR1C7 q)*t)/q^3
def numeratorR1C7 (k t : ℝ) : ℝ := 66413720518 + (-2)*t + 35423567644*k + 7872422384*k^2 + 933073920*k^3 + 62206976*k^4 + 2211840*k^5 + 32768*k^6
theorem coordR1C7_fraction {k : ℝ} (hq : 45+4*k ≠ 0) (t : ℝ) :
  coordR1C7 k t = numeratorR1C7 k t/(8*(45+4*k)^5) := by
  unfold coordR1C7 lowerR1C7 upperR1C7 numeratorR1C7
  field_simp [hq]
  ring

def wordR1C8 (k : ℤ) : List ℤ := [89 + 8*k, (-1937) + (-352)*k + (-16)*k^2, (-1892) + (-348)*k + (-16)*k^2, (-1892) + (-348)*k + (-16)*k^2, (-1903) + (-349)*k + (-16)*k^2, (-1915) + (-350)*k + (-16)*k^2]
def lowerR1C8 (q : ℝ) : ℝ := (1/2:ℝ)/q^2 + (-1/8:ℝ)/q^1 + (1/8:ℝ)
def upperR1C8 (q : ℝ) : ℝ := (5/6:ℝ)/q^2 + (-1/8:ℝ)/q^1 + (1/8:ℝ)
def coordR1C8 (k t : ℝ) : ℝ :=
  let q := 45+4*k
  q-1/(2*q)-(lowerR1C8 q+(upperR1C8 q-lowerR1C8 q)*t)/q^3
def numeratorR1C8 (k t : ℝ) : ℝ := 199241161548 + (-8)*t + 106270702932*k + 23617267152*k^2 + 2799221760*k^3 + 186620928*k^4 + 6635520*k^5 + 98304*k^6
theorem coordR1C8_fraction {k : ℝ} (hq : 45+4*k ≠ 0) (t : ℝ) :
  coordR1C8 k t = numeratorR1C8 k t/(24*(45+4*k)^5) := by
  unfold coordR1C8 lowerR1C8 upperR1C8 numeratorR1C8
  field_simp [hq]
  ring

def order2 (k : ℤ) : ℤ := 46+4*k
def wordR2C0 (k : ℤ) : List ℤ := [91 + 8*k, (-2026) + (-360)*k + (-16)*k^2, (-1979) + (-356)*k + (-16)*k^2, (-2070) + (-364)*k + (-16)*k^2]
def lowerR2C0 (_q : ℝ) : ℝ := (-3/4:ℝ)
def upperR2C0 (q : ℝ) : ℝ := (-1)/q^1 + (1/8:ℝ)
def coordR2C0 (k t : ℝ) : ℝ :=
  let q := 46+4*k
  q-1/(2*q)-(lowerR2C0 q+(upperR2C0 q-lowerR2C0 q)*t)/q^3
def numeratorR2C0 (k t : ℝ) : ℝ := 1647314740 + (-314)*t + 716291416*k + (-28)*k*t + 124581248*k^2 + 10833664*k^3 + 471040*k^4 + 8192*k^5
theorem coordR2C0_fraction {k : ℝ} (hq : 46+4*k ≠ 0) (t : ℝ) :
  coordR2C0 k t = numeratorR2C0 k t/(8*(46+4*k)^4) := by
  unfold coordR2C0 lowerR2C0 upperR2C0 numeratorR2C0
  field_simp [hq]
  ring

def wordR2C1 (k : ℤ) : List ℤ := [91 + 8*k, (-2026) + (-360)*k + (-16)*k^2, (-1980) + (-356)*k + (-16)*k^2, (-1980) + (-356)*k + (-16)*k^2]
def lowerR2C1 (q : ℝ) : ℝ := (3/4:ℝ)/q^1 + (1/8:ℝ)
def upperR2C1 (_q : ℝ) : ℝ := (3/4:ℝ)
def coordR2C1 (k t : ℝ) : ℝ :=
  let q := 46+4*k
  q-1/(2*q)-(lowerR2C1 q+(upperR2C1 q-lowerR2C1 q)*t)/q^3
def numeratorR2C1 (k t : ℝ) : ℝ := 1647314412 + (-224)*t + 716291388*k + (-20)*k*t + 124581248*k^2 + 10833664*k^3 + 471040*k^4 + 8192*k^5
theorem coordR2C1_fraction {k : ℝ} (hq : 46+4*k ≠ 0) (t : ℝ) :
  coordR2C1 k t = numeratorR2C1 k t/(8*(46+4*k)^4) := by
  unfold coordR2C1 lowerR2C1 upperR2C1 numeratorR2C1
  field_simp [hq]
  ring

def wordR2C2 (k : ℤ) : List ℤ := [91 + 8*k, (-2026) + (-360)*k + (-16)*k^2, (-1979) + (-356)*k + (-16)*k^2, (-2070) + (-364)*k + (-16)*k^2, (-56) + (-5)*k]
def lowerR2C2 (q : ℝ) : ℝ := (-1)/q^1 + (1/8:ℝ)
def upperR2C2 (q : ℝ) : ℝ := (-1/8:ℝ)/q^2 + (-1/4:ℝ)/q^1 + (1/8:ℝ)
def coordR2C2 (k t : ℝ) : ℝ :=
  let q := 46+4*k
  q-1/(2*q)-(lowerR2C2 q+(upperR2C2 q-lowerR2C2 q)*t)/q^3
def numeratorR2C2 (k t : ℝ) : ℝ := 75776463596 + (-275)*t + 39538661552*k + (-24)*k*t + 8595902960*k^2 + 996673536*k^3 + 65002496*k^4 + 2260992*k^5 + 32768*k^6
theorem coordR2C2_fraction {k : ℝ} (hq : 46+4*k ≠ 0) (t : ℝ) :
  coordR2C2 k t = numeratorR2C2 k t/(8*(46+4*k)^5) := by
  unfold coordR2C2 lowerR2C2 upperR2C2 numeratorR2C2
  field_simp [hq]
  ring

def wordR2C3 (k : ℤ) : List ℤ := [91 + 8*k, (-2026) + (-360)*k + (-16)*k^2, (-1980) + (-356)*k + (-16)*k^2, (-1980) + (-356)*k + (-16)*k^2, (-1991) + (-357)*k + (-16)*k^2]
def lowerR2C3 (q : ℝ) : ℝ := 1/q^2 + (-1/4:ℝ)/q^1 + (1/8:ℝ)
def upperR2C3 (q : ℝ) : ℝ := (1/3:ℝ)/q^1 + (1/8:ℝ)
def coordR2C3 (k t : ℝ) : ℝ :=
  let q := 46+4*k
  q-1/(2*q)-(lowerR2C3 q+(upperR2C3 q-lowerR2C3 q)*t)/q^3
def numeratorR2C3 (k t : ℝ) : ℝ := 227329389936 + (-620)*t + 118615984584*k + (-56)*k*t + 25787708880*k^2 + 2990020608*k^3 + 195007488*k^4 + 6782976*k^5 + 98304*k^6
theorem coordR2C3_fraction {k : ℝ} (hq : 46+4*k ≠ 0) (t : ℝ) :
  coordR2C3 k t = numeratorR2C3 k t/(24*(46+4*k)^5) := by
  unfold coordR2C3 lowerR2C3 upperR2C3 numeratorR2C3
  field_simp [hq]
  ring

def wordR2C4 (k : ℤ) : List ℤ := [91 + 8*k, (-2026) + (-360)*k + (-16)*k^2, (-1980) + (-356)*k + (-16)*k^2, (-1980) + (-356)*k + (-16)*k^2, (-1992) + (-357)*k + (-16)*k^2]
def lowerR2C4 (q : ℝ) : ℝ := (1/3:ℝ)/q^1 + (1/8:ℝ)
def upperR2C4 (q : ℝ) : ℝ := (3/4:ℝ)/q^1 + (1/8:ℝ)
def coordR2C4 (k t : ℝ) : ℝ :=
  let q := 46+4*k
  q-1/(2*q)-(lowerR2C4 q+(upperR2C4 q-lowerR2C4 q)*t)/q^3
def numeratorR2C4 (k t : ℝ) : ℝ := 4941943246 + (-10)*t + 2148874164*k + 373743744*k^2 + 32500992*k^3 + 1413120*k^4 + 24576*k^5
theorem coordR2C4_fraction {k : ℝ} (hq : 46+4*k ≠ 0) (t : ℝ) :
  coordR2C4 k t = numeratorR2C4 k t/(24*(46+4*k)^4) := by
  unfold coordR2C4 lowerR2C4 upperR2C4 numeratorR2C4
  field_simp [hq]
  ring

def wordR2C5 (k : ℤ) : List ℤ := [91 + 8*k, (-2026) + (-360)*k + (-16)*k^2, (-1979) + (-356)*k + (-16)*k^2, (-2070) + (-364)*k + (-16)*k^2, (-56) + (-5)*k, 1991 + 357*k + 16*k^2]
def lowerR2C5 (q : ℝ) : ℝ := (-1/8:ℝ)/q^2 + (-1/4:ℝ)/q^1 + (1/8:ℝ)
def upperR2C5 (q : ℝ) : ℝ := (1/2:ℝ)/q^2 + (-1/4:ℝ)/q^1 + (1/8:ℝ)
def coordR2C5 (k t : ℝ) : ℝ :=
  let q := 46+4*k
  q-1/(2*q)-(lowerR2C5 q+(upperR2C5 q-lowerR2C5 q)*t)/q^3
def numeratorR2C5 (k t : ℝ) : ℝ := 75776463321 + (-5)*t + 39538661528*k + 8595902960*k^2 + 996673536*k^3 + 65002496*k^4 + 2260992*k^5 + 32768*k^6
theorem coordR2C5_fraction {k : ℝ} (hq : 46+4*k ≠ 0) (t : ℝ) :
  coordR2C5 k t = numeratorR2C5 k t/(8*(46+4*k)^5) := by
  unfold coordR2C5 lowerR2C5 upperR2C5 numeratorR2C5
  field_simp [hq]
  ring

def wordR2C6 (k : ℤ) : List ℤ := [91 + 8*k, (-2026) + (-360)*k + (-16)*k^2, (-1980) + (-356)*k + (-16)*k^2, (-1980) + (-356)*k + (-16)*k^2, (-1991) + (-357)*k + (-16)*k^2, (-2014) + (-359)*k + (-16)*k^2]
def lowerR2C6 (q : ℝ) : ℝ := (1/2:ℝ)/q^2 + (-1/4:ℝ)/q^1 + (1/8:ℝ)
def upperR2C6 (q : ℝ) : ℝ := (2/3:ℝ)/q^2 + (-1/4:ℝ)/q^1 + (1/8:ℝ)
def coordR2C6 (k t : ℝ) : ℝ :=
  let q := 46+4*k
  q-1/(2*q)-(lowerR2C6 q+(upperR2C6 q-lowerR2C6 q)*t)/q^3
def numeratorR2C6 (k t : ℝ) : ℝ := 227329389948 + (-4)*t + 118615984584*k + 25787708880*k^2 + 2990020608*k^3 + 195007488*k^4 + 6782976*k^5 + 98304*k^6
theorem coordR2C6_fraction {k : ℝ} (hq : 46+4*k ≠ 0) (t : ℝ) :
  coordR2C6 k t = numeratorR2C6 k t/(24*(46+4*k)^5) := by
  unfold coordR2C6 lowerR2C6 upperR2C6 numeratorR2C6
  field_simp [hq]
  ring

def wordR2C7 (k : ℤ) : List ℤ := [91 + 8*k, (-2026) + (-360)*k + (-16)*k^2, (-1980) + (-356)*k + (-16)*k^2, (-1980) + (-356)*k + (-16)*k^2, (-1991) + (-357)*k + (-16)*k^2, (-2015) + (-359)*k + (-16)*k^2]
def lowerR2C7 (q : ℝ) : ℝ := (2/3:ℝ)/q^2 + (-1/4:ℝ)/q^1 + (1/8:ℝ)
def upperR2C7 (q : ℝ) : ℝ := 1/q^2 + (-1/4:ℝ)/q^1 + (1/8:ℝ)
def coordR2C7 (k t : ℝ) : ℝ :=
  let q := 46+4*k
  q-1/(2*q)-(lowerR2C7 q+(upperR2C7 q-lowerR2C7 q)*t)/q^3
def numeratorR2C7 (k t : ℝ) : ℝ := 227329389944 + (-8)*t + 118615984584*k + 25787708880*k^2 + 2990020608*k^3 + 195007488*k^4 + 6782976*k^5 + 98304*k^6
theorem coordR2C7_fraction {k : ℝ} (hq : 46+4*k ≠ 0) (t : ℝ) :
  coordR2C7 k t = numeratorR2C7 k t/(24*(46+4*k)^5) := by
  unfold coordR2C7 lowerR2C7 upperR2C7 numeratorR2C7
  field_simp [hq]
  ring

def order3 (k : ℤ) : ℤ := 47+4*k
def wordR3C0 (k : ℤ) : List ℤ := [93 + 8*k, (-2117) + (-368)*k + (-16)*k^2, (-2069) + (-364)*k + (-16)*k^2, (-2162) + (-372)*k + (-16)*k^2]
def lowerR3C0 (_q : ℝ) : ℝ := (-3/4:ℝ)
def upperR3C0 (q : ℝ) : ℝ := (-1)/q^1 + (1/8:ℝ)
def coordR3C0 (k t : ℝ) : ℝ :=
  let q := 47+4*k
  q-1/(2*q)-(lowerR3C0 q+(upperR3C0 q-lowerR3C0 q)*t)/q^3
def numeratorR3C0 (k t : ℝ) : ℝ := 1834345046 + (-321)*t + 780642952*k + (-28)*k*t + 132884416*k^2 + 11309824*k^3 + 481280*k^4 + 8192*k^5
theorem coordR3C0_fraction {k : ℝ} (hq : 47+4*k ≠ 0) (t : ℝ) :
  coordR3C0 k t = numeratorR3C0 k t/(8*(47+4*k)^4) := by
  unfold coordR3C0 lowerR3C0 upperR3C0 numeratorR3C0
  field_simp [hq]
  ring

def wordR3C1 (k : ℤ) : List ℤ := [93 + 8*k, (-2117) + (-368)*k + (-16)*k^2, (-2070) + (-364)*k + (-16)*k^2, (-2070) + (-364)*k + (-16)*k^2]
def lowerR3C1 (q : ℝ) : ℝ := (3/4:ℝ)/q^1 + (1/8:ℝ)
def upperR3C1 (_q : ℝ) : ℝ := (3/4:ℝ)
def coordR3C1 (k t : ℝ) : ℝ :=
  let q := 47+4*k
  q-1/(2*q)-(lowerR3C1 q+(upperR3C1 q-lowerR3C1 q)*t)/q^3
def numeratorR3C1 (k t : ℝ) : ℝ := 1834344711 + (-229)*t + 780642924*k + (-20)*k*t + 132884416*k^2 + 11309824*k^3 + 481280*k^4 + 8192*k^5
theorem coordR3C1_fraction {k : ℝ} (hq : 47+4*k ≠ 0) (t : ℝ) :
  coordR3C1 k t = numeratorR3C1 k t/(8*(47+4*k)^4) := by
  unfold coordR3C1 lowerR3C1 upperR3C1 numeratorR3C1
  field_simp [hq]
  ring

def wordR3C2 (k : ℤ) : List ℤ := [93 + 8*k, (-2117) + (-368)*k + (-16)*k^2, (-2069) + (-364)*k + (-16)*k^2, (-2162) + (-372)*k + (-16)*k^2, (-57) + (-5)*k]
def lowerR3C2 (q : ℝ) : ℝ := (-1)/q^1 + (1/8:ℝ)
def upperR3C2 (q : ℝ) : ℝ := (-1/8:ℝ)/q^2 + (-3/8:ℝ)/q^1 + (1/8:ℝ)
def coordR3C2 (k t : ℝ) : ℝ :=
  let q := 47+4*k
  q-1/(2*q)-(lowerR3C2 q+(upperR3C2 q-lowerR3C2 q)*t)/q^3
def numeratorR3C2 (k t : ℝ) : ℝ := 86214202075 + (-234)*t + 44027596328*k + (-20)*k*t + 9368139248*k^2 + 1063099392*k^3 + 67859456*k^4 + 2310144*k^5 + 32768*k^6
theorem coordR3C2_fraction {k : ℝ} (hq : 47+4*k ≠ 0) (t : ℝ) :
  coordR3C2 k t = numeratorR3C2 k t/(8*(47+4*k)^5) := by
  unfold coordR3C2 lowerR3C2 upperR3C2 numeratorR3C2
  field_simp [hq]
  ring

def wordR3C3 (k : ℤ) : List ℤ := [93 + 8*k, (-2117) + (-368)*k + (-16)*k^2, (-2069) + (-364)*k + (-16)*k^2, (-2162) + (-372)*k + (-16)*k^2, (-58) + (-5)*k]
def lowerR3C3 (q : ℝ) : ℝ := (3/4:ℝ)/q^2 + (-3/8:ℝ)/q^1 + (1/8:ℝ)
def upperR3C3 (q : ℝ) : ℝ := (-5/8:ℝ)/q^2 + (1/8:ℝ)/q^1 + (1/8:ℝ)
def coordR3C3 (k t : ℝ) : ℝ :=
  let q := 47+4*k
  q-1/(2*q)-(lowerR3C3 q+(upperR3C3 q-lowerR3C3 q)*t)/q^3
def numeratorR3C3 (k t : ℝ) : ℝ := 86214201834 + (-177)*t + 44027596308*k + (-16)*k*t + 9368139248*k^2 + 1063099392*k^3 + 67859456*k^4 + 2310144*k^5 + 32768*k^6
theorem coordR3C3_fraction {k : ℝ} (hq : 47+4*k ≠ 0) (t : ℝ) :
  coordR3C3 k t = numeratorR3C3 k t/(8*(47+4*k)^5) := by
  unfold coordR3C3 lowerR3C3 upperR3C3 numeratorR3C3
  field_simp [hq]
  ring

def wordR3C4 (k : ℤ) : List ℤ := [93 + 8*k, (-2117) + (-368)*k + (-16)*k^2, (-2070) + (-364)*k + (-16)*k^2, (-2070) + (-364)*k + (-16)*k^2, (-2082) + (-365)*k + (-16)*k^2]
def lowerR3C4 (q : ℝ) : ℝ := (5/8:ℝ)/q^2 + (1/8:ℝ)/q^1 + (1/8:ℝ)
def upperR3C4 (q : ℝ) : ℝ := (3/4:ℝ)/q^1 + (1/8:ℝ)
def coordR3C4 (k t : ℝ) : ℝ :=
  let q := 47+4*k
  q-1/(2*q)-(lowerR3C4 q+(upperR3C4 q-lowerR3C4 q)*t)/q^3
def numeratorR3C4 (k t : ℝ) : ℝ := 86214201647 + (-230)*t + 44027596292*k + (-20)*k*t + 9368139248*k^2 + 1063099392*k^3 + 67859456*k^4 + 2310144*k^5 + 32768*k^6
theorem coordR3C4_fraction {k : ℝ} (hq : 47+4*k ≠ 0) (t : ℝ) :
  coordR3C4 k t = numeratorR3C4 k t/(8*(47+4*k)^5) := by
  unfold coordR3C4 lowerR3C4 upperR3C4 numeratorR3C4
  field_simp [hq]
  ring

def wordR3C5 (k : ℤ) : List ℤ := [93 + 8*k, (-2117) + (-368)*k + (-16)*k^2, (-2069) + (-364)*k + (-16)*k^2, (-2162) + (-372)*k + (-16)*k^2, (-57) + (-5)*k, 2070 + 364*k + 16*k^2]
def lowerR3C5 (q : ℝ) : ℝ := (-1/8:ℝ)/q^2 + (-3/8:ℝ)/q^1 + (1/8:ℝ)
def upperR3C5 (q : ℝ) : ℝ := (13/32:ℝ)/q^2 + (-3/8:ℝ)/q^1 + (1/8:ℝ)
def coordR3C5 (k t : ℝ) : ℝ :=
  let q := 47+4*k
  q-1/(2*q)-(lowerR3C5 q+(upperR3C5 q-lowerR3C5 q)*t)/q^3
def numeratorR3C5 (k t : ℝ) : ℝ := 344856807364 + (-17)*t + 176110385232*k + 37472556992*k^2 + 4252397568*k^3 + 271437824*k^4 + 9240576*k^5 + 131072*k^6
theorem coordR3C5_fraction {k : ℝ} (hq : 47+4*k ≠ 0) (t : ℝ) :
  coordR3C5 k t = numeratorR3C5 k t/(32*(47+4*k)^5) := by
  unfold coordR3C5 lowerR3C5 upperR3C5 numeratorR3C5
  field_simp [hq]
  ring

def wordR3C6 (k : ℤ) : List ℤ := [93 + 8*k, (-2117) + (-368)*k + (-16)*k^2, (-2069) + (-364)*k + (-16)*k^2, (-2162) + (-372)*k + (-16)*k^2, (-57) + (-5)*k, 2069 + 364*k + 16*k^2]
def lowerR3C6 (q : ℝ) : ℝ := (13/32:ℝ)/q^2 + (-3/8:ℝ)/q^1 + (1/8:ℝ)
def upperR3C6 (q : ℝ) : ℝ := (3/4:ℝ)/q^2 + (-3/8:ℝ)/q^1 + (1/8:ℝ)
def coordR3C6 (k t : ℝ) : ℝ :=
  let q := 47+4*k
  q-1/(2*q)-(lowerR3C6 q+(upperR3C6 q-lowerR3C6 q)*t)/q^3
def numeratorR3C6 (k t : ℝ) : ℝ := 344856807347 + (-11)*t + 176110385232*k + 37472556992*k^2 + 4252397568*k^3 + 271437824*k^4 + 9240576*k^5 + 131072*k^6
theorem coordR3C6_fraction {k : ℝ} (hq : 47+4*k ≠ 0) (t : ℝ) :
  coordR3C6 k t = numeratorR3C6 k t/(32*(47+4*k)^5) := by
  unfold coordR3C6 lowerR3C6 upperR3C6 numeratorR3C6
  field_simp [hq]
  ring

def wordR3C7 (k : ℤ) : List ℤ := [93 + 8*k, (-2117) + (-368)*k + (-16)*k^2, (-2070) + (-364)*k + (-16)*k^2, (-2070) + (-364)*k + (-16)*k^2, (-2081) + (-365)*k + (-16)*k^2, (-2162) + (-372)*k + (-16)*k^2]
def lowerR3C7 (q : ℝ) : ℝ := (-5/8:ℝ)/q^2 + (1/8:ℝ)/q^1 + (1/8:ℝ)
def upperR3C7 (q : ℝ) : ℝ := (-3/32:ℝ)/q^2 + (1/8:ℝ)/q^1 + (1/8:ℝ)
def coordR3C7 (k t : ℝ) : ℝ :=
  let q := 47+4*k
  q-1/(2*q)-(lowerR3C7 q+(upperR3C7 q-lowerR3C7 q)*t)/q^3
def numeratorR3C7 (k t : ℝ) : ℝ := 344856806628 + (-17)*t + 176110385168*k + 37472556992*k^2 + 4252397568*k^3 + 271437824*k^4 + 9240576*k^5 + 131072*k^6
theorem coordR3C7_fraction {k : ℝ} (hq : 47+4*k ≠ 0) (t : ℝ) :
  coordR3C7 k t = numeratorR3C7 k t/(32*(47+4*k)^5) := by
  unfold coordR3C7 lowerR3C7 upperR3C7 numeratorR3C7
  field_simp [hq]
  ring

def wordR3C8 (k : ℤ) : List ℤ := [93 + 8*k, (-2117) + (-368)*k + (-16)*k^2, (-2069) + (-364)*k + (-16)*k^2, (-2162) + (-372)*k + (-16)*k^2, (-58) + (-5)*k, 2116 + 368*k + 16*k^2]
def lowerR3C8 (q : ℝ) : ℝ := (-3/32:ℝ)/q^2 + (1/8:ℝ)/q^1 + (1/8:ℝ)
def upperR3C8 (q : ℝ) : ℝ := (1/4:ℝ)/q^2 + (1/8:ℝ)/q^1 + (1/8:ℝ)
def coordR3C8 (k t : ℝ) : ℝ :=
  let q := 47+4*k
  q-1/(2*q)-(lowerR3C8 q+(upperR3C8 q-lowerR3C8 q)*t)/q^3
def numeratorR3C8 (k t : ℝ) : ℝ := 344856806611 + (-11)*t + 176110385168*k + 37472556992*k^2 + 4252397568*k^3 + 271437824*k^4 + 9240576*k^5 + 131072*k^6
theorem coordR3C8_fraction {k : ℝ} (hq : 47+4*k ≠ 0) (t : ℝ) :
  coordR3C8 k t = numeratorR3C8 k t/(32*(47+4*k)^5) := by
  unfold coordR3C8 lowerR3C8 upperR3C8 numeratorR3C8
  field_simp [hq]
  ring

def wordR3C9 (k : ℤ) : List ℤ := [93 + 8*k, (-2117) + (-368)*k + (-16)*k^2, (-2070) + (-364)*k + (-16)*k^2, (-2070) + (-364)*k + (-16)*k^2, (-2082) + (-365)*k + (-16)*k^2, (-2070) + (-364)*k + (-16)*k^2]
def lowerR3C9 (q : ℝ) : ℝ := (1/4:ℝ)/q^2 + (1/8:ℝ)/q^1 + (1/8:ℝ)
def upperR3C9 (q : ℝ) : ℝ := (5/8:ℝ)/q^2 + (1/8:ℝ)/q^1 + (1/8:ℝ)
def coordR3C9 (k t : ℝ) : ℝ :=
  let q := 47+4*k
  q-1/(2*q)-(lowerR3C9 q+(upperR3C9 q-lowerR3C9 q)*t)/q^3
def numeratorR3C9 (k t : ℝ) : ℝ := 86214201650 + (-3)*t + 44027596292*k + 9368139248*k^2 + 1063099392*k^3 + 67859456*k^4 + 2310144*k^5 + 32768*k^6
theorem coordR3C9_fraction {k : ℝ} (hq : 47+4*k ≠ 0) (t : ℝ) :
  coordR3C9 k t = numeratorR3C9 k t/(8*(47+4*k)^5) := by
  unfold coordR3C9 lowerR3C9 upperR3C9 numeratorR3C9
  field_simp [hq]
  ring

end ArithmeticTopology.Jq2Margins
#print axioms ArithmeticTopology.Jq2Margins.coordR0C0_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR0C1_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR0C2_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR0C3_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR0C4_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR0C5_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR0C6_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR0C7_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR1C0_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR1C1_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR1C2_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR1C3_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR1C4_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR1C5_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR1C6_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR1C7_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR1C8_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR2C0_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR2C1_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR2C2_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR2C3_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR2C4_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR2C5_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR2C6_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR2C7_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR3C0_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR3C1_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR3C2_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR3C3_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR3C4_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR3C5_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR3C6_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR3C7_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR3C8_fraction
#print axioms ArithmeticTopology.Jq2Margins.coordR3C9_fraction
