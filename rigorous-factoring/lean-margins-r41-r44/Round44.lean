import Ledger

open Ledger
namespace Round44
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def b : Q := (42529 / 50000)
def k : Q := (25127 / 25000)
def t : Q := (36889 / 50000)
def xi : Q := (1 / 100000000)
def scalar : Q := (707107 / 1000000)
def ratio : Q := (71437 / 100000)
def m : Q := 262144
def v : Q := 1048576
def grid : Q := 1000000000000
def cap : Q := (19431417 / 10000000)
def timer : Q := (97163 / 50000)
def slope : Q := (51 / 100)
def shrink : Q := (8 / 25)
def z : Q := (((3 * k) * (t ^ 2)) / 2)
def h : Q := (z * ((1 / 2) + (1 / (100 * m))))
def x : Q := (ratio * h)
def rho : Q := (1 / ((3 * k) * b))
def width : Q := (((b + (rho * ((1 + (2 * h)) + (1 / v)))) + (3 * xi)) / ((2 * b) - (k / 3)))
def nearPoint : Q := (((k * width) / 3) + ((1 + (2 * h)) * rho))
def farPoint : Q := ((k * slope) / (3 * shrink))
def topPoint : Q := (k / (3 * ratio))
def nearJoint : Q := (nearPoint + (rho / v))
def farJoint : Q := (farPoint + ((1 + (slope * x)) * rho))
def topJoint : Q := (topPoint + rho)
def pad : Q := (b + (2 * xi))
def offset : Q := (b + xi)
def delta : Q := (t / m)
def unit : Q := ((2 * scalar) * delta)
def trim : Q := (1 - (1 / (2 * m)))
def j : Q := ((cap - b) - (2 * xi))
def ka : Q := (4 / ((3 * b) * j))
def ra : Q := (1 / ((3 * ka) * b))
def inner : Q := (7773 / 4000)
theorem fieldGuards :
    ((2 * b) : Q) > ((k / 3) : Q) ∧
    (shrink : Q) > (0 : Q) ∧
    (slope : Q) > (shrink : Q) ∧
    ((2 * slope) : Q) > (1 : Q) ∧
    (nearPoint : Q) > ((max farPoint topPoint) : Q) ∧
    (nearJoint : Q) > ((max farJoint topJoint) : Q) ∧
    (((((2 * width) - 1) * b) - nearJoint) : Q) = ((3 * xi) : Q) ∧
    ((((2 * width) - 1) * b) : Q) > (((1 + (slope * x)) * rho) : Q) ∧
    (b : Q) > ((rho / v) : Q) ∧
    (width : Q) > (1 : Q) ∧
    ((shrink * (width + ((1 + (2 * h)) / ((k ^ 2) * b)))) : Q) > (slope : Q) ∧
    (h : Q) > ((slope * x) : Q) ∧
    (((2 * h) - ((2 + shrink) * x)) : Q) > ((13 / 100) : Q) ∧
    ((1 / 2) : Q) > (h : Q) ∧
    ((15 / 4) : Q) > (((1 + (2 * h)) / (k ^ 3)) : Q) ∧
    ((((255 * (1 - h)) - (513 * x)) / 512) : Q) > ((3 / 1000000) : Q) ∧
    (15 : Q) > ((33 * x) : Q) ∧
    ((((2 * h) / (k ^ 3)) + ((width * b) / k)) : Q) > (0 : Q) ∧
    ((15 * ((1 + (2 * h)) + ((width * b) * (k ^ 2)))) : Q) > (33 : Q) ∧
    (((36 * k) / 25) : Q) > ((nearPoint + xi) : Q) ∧
    (((25 * k) / 12) : Q) > ((nearJoint + xi) : Q) := by decide +kernel

theorem gridGuards :
    ((2 * (scalar ^ 2)) : Q) > (1 : Q) ∧
    (h : Q) < ((trim * z) : Q) ∧
    (x : Q) < ((trim * z) : Q) ∧
    ((trim * z) : Q) < (z : Q) ∧
    (z : Q) < ((min (2 * h) 1) : Q) ∧
    ((((2 * m) - 1) - (m / 2)) : Q) > (0 : Q) ∧
    (((1 + h) - z) : Q) ≥ ((1 - h) : Q) ∧
    ((2 - ((2 * (1 - trim)) * m)) : Q) > (0 : Q) ∧
    (h : Q) > (x : Q) ∧
    (1 : Q) < (k : Q) ∧
    (k : Q) < (2 : Q) := by decide +kernel

def nearRaw : Q := (pad + nearJoint)
theorem nearRawPrice :
    (nearRaw : Q) < (cap : Q) ∧
    ((cap - nearRaw) : Q) = ((10099905625761223 / 16872324595712000000000) : Q) := by decide +kernel

def farRaw : Q := (pad + farJoint)
theorem farRawPrice :
    (farRaw : Q) < (cap : Q) ∧
    ((cap - farRaw) : Q) = ((9279479012065953060127639213 / 84040182634905600000000000000) : Q) := by decide +kernel

def topRaw : Q := (pad + topJoint)
theorem topRawPrice :
    (topRaw : Q) < (cap : Q) ∧
    ((cap - topRaw) : Q) = ((222978909798870281391 / 954243107937137500000) : Q) := by decide +kernel

def nearTest : Q := (pad + nearPoint)
theorem nearTestPrice :
    (nearTest : Q) < (cap : Q) ∧
    ((cap - nearTest) : Q) = ((2089085409073997158901 / 2152689278193106944000000000) : Q) := by decide +kernel

def trialDivision : Q := b
theorem trialDivisionPrice :
    (trialDivision : Q) < (cap : Q) ∧
    ((cap - trialDivision) : Q) = ((10925617 / 10000000) : Q) := by decide +kernel

def assembly : Q := (2 * b)
theorem assemblyPrice :
    (assembly : Q) < (cap : Q) ∧
    ((cap - assembly) : Q) = ((2419817 / 10000000) : Q) := by decide +kernel

def dependence : Q := (2 * b)
theorem dependencePrice :
    (dependence : Q) < (cap : Q) ∧
    ((cap - dependence) : Q) = ((2419817 / 10000000) : Q) := by decide +kernel

def products : Q := ((35 * b) / 17)
theorem productsPrice :
    (products : Q) < (cap : Q) ∧
    ((cap - products) : Q) = ((32631089 / 170000000) : Q) := by decide +kernel

def shortProbes : Q := 0
theorem shortProbesPrice :
    (shortProbes : Q) < (cap : Q) ∧
    ((cap - shortProbes) : Q) = ((19431417 / 10000000) : Q) := by decide +kernel

def retainedSigns : Q := b
theorem retainedSignsPrice :
    (retainedSigns : Q) < (cap : Q) ∧
    ((cap - retainedSigns) : Q) = ((10925617 / 10000000) : Q) := by decide +kernel

def expandedSigns : Q := (2 * b)
theorem expandedSignsPrice :
    (expandedSigns : Q) < (cap : Q) ∧
    ((cap - expandedSigns) : Q) = ((2419817 / 10000000) : Q) := by decide +kernel

def admissions : Q := offset
theorem admissionsPrice :
    (admissions : Q) < (cap : Q) ∧
    ((cap - admissions) : Q) = ((109256169 / 100000000) : Q) := by decide +kernel

def splitBatch : Q := ((201 * t) / 100)
theorem splitBatchPrice :
    (splitBatch : Q) < (cap : Q) ∧
    ((cap - splitBatch) : Q) = ((4602039 / 10000000) : Q) := by decide +kernel

def farRad : Q := (((2 * shrink) * x) / (3 * k))
def farLedgerHi : Q := (124714943498469 / 500000000000000)
theorem farLedgerBracket :
    ((farLedgerHi - (1 / 1000000000000000)) : Q) ≥ (0 : Q) ∧
    (((farLedgerHi - (1 / 1000000000000000)) ^ 2) : Q) ≤ (farRad : Q) ∧
    (farRad : Q) < ((farLedgerHi ^ 2) : Q) := by decide +kernel

def farLedgerTest : Q := ((pad + farPoint) + ((201 / 100) * farLedgerHi))
theorem farLedgerTestPrice :
    (farLedgerTest : Q) < (cap : Q) ∧
    ((cap - farLedgerTest) : Q) = ((2862942856807731 / 50000000000000000) : Q) := by decide +kernel

def farCheckerHi : Q := (2300584644883403715 / 9223372036854775808)
theorem farCheckerBracket :
    ((farCheckerHi - (1 / 18446744073709551616)) : Q) ≥ (0 : Q) ∧
    (((farCheckerHi - (1 / 18446744073709551616)) ^ 2) : Q) ≤ (farRad : Q) ∧
    (farRad : Q) < ((farCheckerHi ^ 2) : Q) := by decide +kernel

def farCheckerTest : Q := ((pad + farPoint) + ((201 / 100) * farCheckerHi))
theorem farCheckerTestPrice :
    (farCheckerTest : Q) < (cap : Q) ∧
    ((cap - farCheckerTest) : Q) = ((825187096518551299140621 / 14411518807585587200000000) : Q) := by decide +kernel

def farAuditHi : Q := (1177899338180302701891 / 4722366482869645213696)
theorem farAuditBracket :
    ((farAuditHi - (1 / 4722366482869645213696)) : Q) ≥ (0 : Q) ∧
    (((farAuditHi - (1 / 4722366482869645213696)) ^ 2) : Q) ≤ (farRad : Q) ∧
    (farRad : Q) < ((farAuditHi ^ 2) : Q) := by decide +kernel

def farAuditTest : Q := ((pad + farPoint) + ((201 / 100) * farAuditHi))
theorem farAuditTestPrice :
    (farAuditTest : Q) < (cap : Q) ∧
    ((cap - farAuditTest) : Q) = ((422495793417498265753576077 / 7378697629483820646400000000) : Q) := by decide +kernel

def farIndependentHi : Q := (1948670992163577375043 / 7812500000000000000000)
theorem farIndependentBracket :
    ((farIndependentHi - (1 / 1000000000000000000000000)) : Q) ≥ (0 : Q) ∧
    (((farIndependentHi - (1 / 1000000000000000000000000)) ^ 2) : Q) ≤ (farRad : Q) ∧
    (farRad : Q) < ((farIndependentHi ^ 2) : Q) := by decide +kernel

def farIndependentTest : Q := ((pad + farPoint) + ((201 / 100) * farIndependentHi))
theorem farIndependentTestPrice :
    (farIndependentTest : Q) < (cap : Q) ∧
    ((cap - farIndependentTest) : Q) = ((44733482137620947616357 / 781250000000000000000000) : Q) := by decide +kernel

def topRad : Q := ((2 * x) / (3 * k))
def topLedgerHi : Q := (440933911315323 / 1000000000000000)
theorem topLedgerBracket :
    ((topLedgerHi - (1 / 1000000000000000)) : Q) ≥ (0 : Q) ∧
    (((topLedgerHi - (1 / 1000000000000000)) ^ 2) : Q) ≤ (topRad : Q) ∧
    (topRad : Q) < ((topLedgerHi ^ 2) : Q) := by decide +kernel

def topLedgerTest : Q := ((pad + topPoint) + ((2 * scalar) * topLedgerHi))
theorem topLedgerTestPrice :
    (topLedgerTest : Q) < (cap : Q) ∧
    ((cap - topLedgerTest) : Q) = ((511783776916364671529 / 107155500000000000000000000) : Q) := by decide +kernel

def topCheckerHi : Q := (1016724376931687557 / 2305843009213693952)
theorem topCheckerBracket :
    ((topCheckerHi - (1 / 18446744073709551616)) : Q) ≥ (0 : Q) ∧
    (((topCheckerHi - (1 / 18446744073709551616)) ^ 2) : Q) ≤ (topRad : Q) ∧
    (topRad : Q) < ((topCheckerHi ^ 2) : Q) := by decide +kernel

def topCheckerTest : Q := ((pad + topPoint) + ((2 * scalar) * topCheckerHi))
theorem topCheckerTestPrice :
    (topCheckerTest : Q) < (cap : Q) ∧
    ((cap - topCheckerTest) : Q) = ((29502326109150704330060287 / 6177094014344949556838400000000) : Q) := by decide +kernel

def topAuditHi : Q := (520562880989024029169 / 1180591620717411303424)
theorem topAuditBracket :
    ((topAuditHi - (1 / 4722366482869645213696)) : Q) ≥ (0 : Q) ∧
    (((topAuditHi - (1 / 4722366482869645213696)) ^ 2) : Q) ≤ (topRad : Q) ∧
    (topRad : Q) < ((topAuditHi ^ 2) : Q) := by decide +kernel

def topAuditTest : Q := ((pad + topPoint) + ((2 * scalar) * topAuditHi))
theorem topAuditTestPrice :
    (topAuditTest : Q) < (cap : Q) ∧
    ((cap - topAuditTest) : Q) = ((15105190967885217444793970819 / 3162672135344614173101260800000000) : Q) := by decide +kernel

def topIndependentHi : Q := (4409339113153226152227 / 10000000000000000000000)
theorem topIndependentBracket :
    ((topIndependentHi - (1 / 1000000000000000000000000)) : Q) ≥ (0 : Q) ∧
    (((topIndependentHi - (1 / 1000000000000000000000000)) ^ 2) : Q) ≤ (topRad : Q) ∧
    (topRad : Q) < ((topIndependentHi ^ 2) : Q) := by decide +kernel

def topIndependentTest : Q := ((pad + topPoint) + ((2 * scalar) * topIndependentHi))
theorem topIndependentTestPrice :
    (topIndependentTest : Q) < (cap : Q) ∧
    ((cap - topIndependentTest) : Q) = ((5117837769746741345776417121 / 1071555000000000000000000000000000) : Q) := by decide +kernel

def s : Q := 198236
def skipTo : Q := 205102
def last : Q := 259158
def shareOne : Q := (435337 / (10 ^ 6))
def shareTwo : Q := (1 - shareOne)
def muOne : Q := (shareOne - ((((9 / 2) * unit) * (delta ^ 2)) * (squares s)))
def tailOne : Q := ((2 * muOne) / (9 * (t ^ 2)))
def hiOne : Q := (435971433 / (2 ^ 30))
theorem allocationOne :
    (0 : Q) < (muOne : Q) ∧
    (muOne : Q) < (shareOne : Q) ∧
    (shareOne : Q) < (1 : Q) ∧
    (0 : Q) < ((hiOne - (1 / (2 ^ 30))) : Q) ∧
    (((hiOne - (1 / (2 ^ 30))) ^ 3) : Q) < (muOne : Q) ∧
    (muOne : Q) < ((hiOne ^ 3) : Q) ∧
    (((6 * (min unit tailOne)) / k) : Q) > ((1 / (2 ^ 17)) : Q) ∧
    (((timer - inner) * hiOne) : Q) > ((4 / (10 ^ 6)) : Q) := by decide +kernel

def muTwo : Q := (shareTwo - ((((9 / 2) * unit) * (delta ^ 2)) * ((squares last) - (squares skipTo))))
def tailTwo : Q := ((2 * muTwo) / (9 * (t ^ 2)))
def hiTwo : Q := (569953169 / (2 ^ 30))
theorem allocationTwo :
    (0 : Q) < (muTwo : Q) ∧
    (muTwo : Q) < (shareTwo : Q) ∧
    (shareTwo : Q) < (1 : Q) ∧
    (0 : Q) < ((hiTwo - (1 / (2 ^ 30))) : Q) ∧
    (((hiTwo - (1 / (2 ^ 30))) ^ 3) : Q) < (muTwo : Q) ∧
    (muTwo : Q) < ((hiTwo ^ 3) : Q) ∧
    (((6 * (min unit tailTwo)) / k) : Q) > ((1 / (2 ^ 17)) : Q) ∧
    (((timer - inner) * hiTwo) : Q) > ((4 / (10 ^ 6)) : Q) := by decide +kernel

def total : Q := (((((s + last) - skipTo) * unit) + tailOne) + tailTwo)
def draws : Q := (offset + total)
theorem drawsPrice :
    (draws : Q) < (cap : Q) ∧
    ((cap - draws) : Q) = ((22791883061000904246359224865573 / 2757820865121898470781747200000000000) : Q) := by decide +kernel

def harvestOne : Q := (draws + unit)
theorem harvestOnePrice :
    (harvestOne : Q) < (cap : Q) ∧
    ((cap - harvestOne) : Q) = ((11815275400957848000304251523877 / 2757820865121898470781747200000000000) : Q) := by decide +kernel

def timerOne : Q := ((((offset + ((last - skipTo) * unit)) + tailOne) + tailTwo) + (timer * hiOne))
theorem timerOnePrice :
    (timerOne : Q) < (cap : Q) ∧
    ((cap - timerOne) : Q) = ((444852283869621930754365313829 / 2757820865121898470781747200000000000) : Q) := by decide +kernel

def harvestTwo : Q := ((offset + ((last + 1) * unit)) + tailTwo)
theorem harvestTwoPrice :
    (harvestTwo : Q) < (cap : Q) ∧
    ((cap - harvestTwo) : Q) = ((81465381191842971292122442267 / 18385472434145989805211648000000000) : Q) := by decide +kernel

def timerTwo : Q := ((offset + tailTwo) + (timer * hiTwo))
theorem timerTwoPrice :
    (timerTwo : Q) < (cap : Q) ∧
    ((cap - timerTwo) : Q) = ((38559678357420640771099155619 / 459636810853649745130291200000000000) : Q) := by decide +kernel

theorem privateGuards :
    (0 : Q) < (s : Q) ∧
    (s : Q) < (skipTo : Q) ∧
    (skipTo : Q) < (last : Q) ∧
    (last : Q) < (m : Q) ∧
    (trim : Q) > (((last / m) ^ 2) : Q) ∧
    ((((3 * total) / k) - (1 / z)) : Q) > (2 : Q) ∧
    ((z / (m ^ 2)) : Q) > ((1 / (2 ^ 40)) : Q) ∧
    ((timer - inner) : Q) = ((1 / (10 ^ 5)) : Q) ∧
    (((total - (s * unit)) - tailOne) : Q) = ((tailTwo + ((last - skipTo) * unit)) : Q) ∧
    ((9 / (24 * m)) : Q) < ((1 - trim) : Q) ∧
    (((5 / 16) / (11 / 16)) : Q) = ((5 / 11) : Q) ∧
    ((5 / 11) : Q) < ((1 / 2) : Q) ∧
    ((((2 ^ 30) / 4) - 19) : Q) > ((24 * m) : Q) := by decide +kernel

theorem runner :
    (timerOne : Q) < (timerTwo : Q) ∧
    (timerTwo : Q) < ((cap - (8 / (10 ^ 8))) : Q) ∧
    (((38863 / 20000) - cap) : Q) = ((83 / (10 ^ 7)) : Q) ∧
    ((cap - (3886273 / 2000000)) : Q) = ((13 / 2500000) : Q) := by decide +kernel

theorem oldMaximum :
    (nearRaw : Q) < (timerTwo : Q) ∧
    (farRaw : Q) < (timerTwo : Q) ∧
    (topRaw : Q) < (timerTwo : Q) ∧
    (nearTest : Q) < (timerTwo : Q) ∧
    (trialDivision : Q) < (timerTwo : Q) ∧
    (assembly : Q) < (timerTwo : Q) ∧
    (dependence : Q) < (timerTwo : Q) ∧
    (products : Q) < (timerTwo : Q) ∧
    (shortProbes : Q) < (timerTwo : Q) ∧
    (retainedSigns : Q) < (timerTwo : Q) ∧
    (expandedSigns : Q) < (timerTwo : Q) ∧
    (admissions : Q) < (timerTwo : Q) ∧
    (splitBatch : Q) < (timerTwo : Q) ∧
    (farLedgerTest : Q) < (timerTwo : Q) ∧
    (farCheckerTest : Q) < (timerTwo : Q) ∧
    (farAuditTest : Q) < (timerTwo : Q) ∧
    (farIndependentTest : Q) < (timerTwo : Q) ∧
    (topLedgerTest : Q) < (timerTwo : Q) ∧
    (topCheckerTest : Q) < (timerTwo : Q) ∧
    (topAuditTest : Q) < (timerTwo : Q) ∧
    (topIndependentTest : Q) < (timerTwo : Q) ∧
    (draws : Q) < (timerTwo : Q) ∧
    (harvestOne : Q) < (timerTwo : Q) ∧
    (timerOne : Q) < (timerTwo : Q) ∧
    (harvestTwo : Q) < (timerTwo : Q) := by decide +kernel

def n : Q := ((2 ^ 800) + 37)
def mb : Q := 801
def dOld : Q := 20369887765439506319223534749129244734556907650573379477111617422439000086741723
theorem dOldOdd :
    (dOld : Q) = (((2 * 10184943882719753159611767374564622367278453825286689738555808711219500043370861) + 1) : Q) ∧
    ((((dOld - 2) ^ 3) * mb) : Q) < (((k ^ 3) * n) : Q) ∧
    (((k ^ 3) * n) : Q) ≤ (((dOld ^ 3) * mb) : Q) := by decide +kernel

def da : Q := 29078072207450434566772881164264430337655132396966094184985732670489221958722431
theorem daOdd :
    (da : Q) = (((2 * 14539036103725217283386440582132215168827566198483047092492866335244610979361215) + 1) : Q) ∧
    ((((da - 2) ^ 3) * mb) : Q) < (((ka ^ 3) * n) : Q) ∧
    (((ka ^ 3) * n) : Q) ≤ (((da ^ 3) * mb) : Q) := by decide +kernel

def eb : Q := (up (((b * dOld) * mb) / k))
def loM : Q := (((n - 1) / da) - 1)
def hiM : Q := (n / da)
def sqrtDa : Q := 5392408757452501816672660231548204620697
def sigma : Q := ((4 * sqrtDa) * eb)
def height : Q := ((hiM + sigma) + (32 * (mb + da)))
def scale : Q := ((da * mb) / ka)
theorem commonAux :
    ((2 ^ 800) : Q) ≤ (n : Q) ∧
    (n : Q) < ((2 ^ 801) : Q) ∧
    ((sqrtDa ^ 2) : Q) ≤ (da : Q) ∧
    (da : Q) < (((sqrtDa + 1) ^ 2) : Q) ∧
    (0 : Q) < (ra : Q) ∧
    (b : Q) > (ra : Q) ∧
    (((15 * (ka ^ 3)) / 4) : Q) > (1 : Q) ∧
    (height : Q) < ((((15 * (da ^ 2)) * mb) / 4) : Q) ∧
    (((3 * (j - ra)) / ka) : Q) > (1 : Q) ∧
    ((((3 * (j - (2 * ra))) / ka) - xi) : Q) > ((1 + (1 / grid)) : Q) ∧
    ((((6 * (j - (2 * ra))) / ka) - ((j + (3 * xi)) / b)) : Q) > ((1 + (1 / grid)) : Q) := by decide +kernel

def parent00 : Q := 1
def g01 : Q := ((3 * (((j - ra) * parent00) - ra)) / ka)
def parent01 : Q := (100000160939 / 100000000000)
def debit01 : Q := parent01
def pt01 : Q := ((((ka * g01) / 3) + ra) / parent00)
theorem parentStep01 :
    (parent01 : Q) = ((min v ((down (grid * (min (g01 - xi) ((2 * g01) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent00 : Q) < (parent01 : Q) ∧
    (parent01 : Q) < (v : Q) := by decide +kernel

def area01 : Q := (((((2 * g01) - debit01) * b) - j) - (2 * xi))
theorem guards01 :
    (parent01 : Q) < (g01 : Q) ∧
    (parent01 : Q) < ((2 * parent00) : Q) ∧
    (g01 : Q) < ((2 * parent00) : Q) ∧
    (area01 : Q) > (xi : Q) ∧
    ((((2 * g01) - debit01) * b) : Q) > (ra : Q) ∧
    (((g01 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g01 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt01 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent00) * b) : Q) > ((2 * pt01) : Q) ∧
    (pt01 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw01 : Q := ((pad + pt01) + ra)
theorem raw01Price :
    (raw01 : Q) = (cap : Q) ∧
    ((cap - raw01) : Q) = (0 : Q) := by decide +kernel

def recognition01 : Q := (pad + pt01)
theorem recognition01Price :
    (recognition01 : Q) < (cap : Q) ∧
    ((cap - recognition01) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w01 : Q := 15772310040089977887047378686863221346547939886544255295000780834225290665053213507
theorem wRounded01 :
    (w01 : Q) = ((up (g01 * eb)) : Q) := by decide +kernel

def wc01 : Q := 13808156094597002988109532080748195906835128568919079871879771995552304214309707262
theorem wcRounded01 :
    (wc01 : Q) = ((up (parent00 * eb)) : Q) := by decide +kernel

def wp01 : Q := 13808178317305340071580171114348031342174139070306647404557727000138556136232586730
theorem wpRounded01 :
    (wp01 : Q) = ((up (parent01 * eb)) : Q) := by decide +kernel

def charge01 : Q := wp01
theorem rounded01 :
    (w01 : Q) > (((max wc01 wp01) + 6) : Q) ∧
    (((max w01 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w01)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w01))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w01 - 1))) - (16 * ((charge01 + mb) + da))) : Q) > ((((hiM + (3 * w01)) + charge01) + 8) : Q) ∧
    ((15 * ((loM + (da * (w01 - 1))) - (16 * ((charge01 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w01)) + charge01) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w01))) / ((3 * da) * wc01)) : Q) < ((pt01 + xi) : Q) ∧
    ((((ka * (height + (da * w01))) / ((3 * da) * wc01)) + (ra * (1 + ((w01 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w01) - charge01) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g02 : Q := ((3 * (((j - ra) * parent01) - ra)) / ka)
def parent02 : Q := (250001781087 / 250000000000)
def debit02 : Q := parent02
def pt02 : Q := ((((ka * g02) / 3) + ra) / parent01)
theorem parentStep02 :
    (parent02 : Q) = ((min v ((down (grid * (min (g02 - xi) ((2 * g02) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent01 : Q) < (parent02 : Q) ∧
    (parent02 : Q) < (v : Q) := by decide +kernel

def area02 : Q := (((((2 * g02) - debit02) * b) - j) - (2 * xi))
theorem guards02 :
    (parent02 : Q) < (g02 : Q) ∧
    (parent02 : Q) < ((2 * parent01) : Q) ∧
    (g02 : Q) < ((2 * parent01) : Q) ∧
    (area02 : Q) > (xi : Q) ∧
    ((((2 * g02) - debit02) * b) : Q) > (ra : Q) ∧
    (((g02 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g02 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt02 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent01) * b) : Q) > ((2 * pt02) : Q) ∧
    (pt02 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw02 : Q := ((pad + pt02) + ra)
theorem raw02Price :
    (raw02 : Q) = (cap : Q) ∧
    ((cap - raw02) : Q) = (0 : Q) := by decide +kernel

def recognition02 : Q := (pad + pt02)
theorem recognition02Price :
    (recognition02 : Q) < (cap : Q) ∧
    ((cap - recognition02) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w02 : Q := 15772348115787061017661646139634398622747644267727716303189324666185290855814028652
theorem wRounded02 :
    (w02 : Q) = ((up (g02 * eb)) : Q) := by decide +kernel

def wc02 : Q := 13808178317305340071580171114348031342174139070306647404557727000138556136232586730
theorem wcRounded02 :
    (wc02 : Q) = ((up (parent01 * eb)) : Q) := by decide +kernel

def wp02 : Q := 13808254468706259218078576412916856321083141037953629593388619062462161183377131871
theorem wpRounded02 :
    (wp02 : Q) = ((up (parent02 * eb)) : Q) := by decide +kernel

def charge02 : Q := wp02
theorem rounded02 :
    (w02 : Q) > (((max wc02 wp02) + 6) : Q) ∧
    (((max w02 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w02)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w02))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w02 - 1))) - (16 * ((charge02 + mb) + da))) : Q) > ((((hiM + (3 * w02)) + charge02) + 8) : Q) ∧
    ((15 * ((loM + (da * (w02 - 1))) - (16 * ((charge02 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w02)) + charge02) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w02))) / ((3 * da) * wc02)) : Q) < ((pt02 + xi) : Q) ∧
    ((((ka * (height + (da * w02))) / ((3 * da) * wc02)) + (ra * (1 + ((w02 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w02) - charge02) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g03 : Q := ((3 * (((j - ra) * parent02) - ra)) / ka)
def parent03 : Q := (500013011331 / 500000000000)
def debit03 : Q := parent03
def pt03 : Q := ((((ka * g03) / 3) + ra) / parent02)
theorem parentStep03 :
    (parent03 : Q) = ((min v ((down (grid * (min (g03 - xi) ((2 * g03) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent02 : Q) < (parent03 : Q) ∧
    (parent03 : Q) < (v : Q) := by decide +kernel

def area03 : Q := (((((2 * g03) - debit03) * b) - j) - (2 * xi))
theorem guards03 :
    (parent03 : Q) < (g03 : Q) ∧
    (parent03 : Q) < ((2 * parent02) : Q) ∧
    (g03 : Q) < ((2 * parent02) : Q) ∧
    (area03 : Q) > (xi : Q) ∧
    ((((2 * g03) - debit03) * b) : Q) > (ra : Q) ∧
    (((g03 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g03 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt03 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent02) * b) : Q) > ((2 * pt03) : Q) ∧
    (pt03 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw03 : Q := ((pad + pt03) + ra)
theorem raw03Price :
    (raw03 : Q) = (cap : Q) ∧
    ((cap - raw03) : Q) = (0 : Q) := by decide +kernel

def recognition03 : Q := (pad + pt03)
theorem recognition03Price :
    (recognition03 : Q) < (cap : Q) ∧
    ((cap - recognition03) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w03 : Q := 15772478591228212129478048132190600841473850640727907527688964476559692791974861993
theorem wRounded03 :
    (w03 : Q) = ((up (g03 * eb)) : Q) := by decide +kernel

def wc03 : Q := 13808254468706259218078576412916856321083141037953629593388619062462161183377131871
theorem wcRounded03 :
    (wc03 : Q) = ((up (parent02 * eb)) : Q) := by decide +kernel

def wp03 : Q := 13808515419575895925944504645120511373844321922959555396800628926163581537425597420
theorem wpRounded03 :
    (wp03 : Q) = ((up (parent03 * eb)) : Q) := by decide +kernel

def charge03 : Q := wp03
theorem rounded03 :
    (w03 : Q) > (((max wc03 wp03) + 6) : Q) ∧
    (((max w03 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w03)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w03))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w03 - 1))) - (16 * ((charge03 + mb) + da))) : Q) > ((((hiM + (3 * w03)) + charge03) + 8) : Q) ∧
    ((15 * ((loM + (da * (w03 - 1))) - (16 * ((charge03 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w03)) + charge03) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w03))) / ((3 * da) * wc03)) : Q) < ((pt03 + xi) : Q) ∧
    ((((ka * (height + (da * w03))) / ((3 * da) * wc03)) + (ra * (1 + ((w03 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w03) - charge03) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g04 : Q := ((3 * (((j - ra) * parent03) - ra)) / ka)
def parent04 : Q := (1000090782229 / 1000000000000)
def debit04 : Q := parent04
def pt04 : Q := ((((ka * g04) / 3) + ra) / parent03)
theorem parentStep04 :
    (parent04 : Q) = ((min v ((down (grid * (min (g04 - xi) ((2 * g04) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent03 : Q) < (parent04 : Q) ∧
    (parent04 : Q) < (v : Q) := by decide +kernel

def area04 : Q := (((((2 * g04) - debit04) * b) - j) - (2 * xi))
theorem guards04 :
    (parent04 : Q) < (g04 : Q) ∧
    (parent04 : Q) < ((2 * parent03) : Q) ∧
    (g04 : Q) < ((2 * parent03) : Q) ∧
    (area04 : Q) > (xi : Q) ∧
    ((((2 * g04) - debit04) * b) : Q) > (ra : Q) ∧
    (((g04 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g04 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt04 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent03) * b) : Q) > ((2 * pt04) : Q) ∧
    (pt04 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw04 : Q := ((pad + pt04) + ra)
theorem raw04Price :
    (raw04 : Q) = (cap : Q) ∧
    ((cap - raw04) : Q) = (0 : Q) := by decide +kernel

def recognition04 : Q := (pad + pt04)
theorem recognition04Price :
    (recognition04 : Q) < (cap : Q) ∧
    ((cap - recognition04) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w04 : Q := 15772925696329676588963591849033552714721938489403951084256156107639368349209456160
theorem wRounded04 :
    (w04 : Q) = ((up (g04 * eb)) : Q) := by decide +kernel

def wc04 : Q := 13808515419575895925944504645120511373844321922959555396800628926163581537425597420
theorem wcRounded04 :
    (wc04 : Q) = ((up (parent03 * eb)) : Q) := by decide +kernel

def wp04 : Q := 13809409629785650438897512324566633236047279738226067926071170275674072230572368391
theorem wpRounded04 :
    (wp04 : Q) = ((up (parent04 * eb)) : Q) := by decide +kernel

def charge04 : Q := wp04
theorem rounded04 :
    (w04 : Q) > (((max wc04 wp04) + 6) : Q) ∧
    (((max w04 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w04)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w04))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w04 - 1))) - (16 * ((charge04 + mb) + da))) : Q) > ((((hiM + (3 * w04)) + charge04) + 8) : Q) ∧
    ((15 * ((loM + (da * (w04 - 1))) - (16 * ((charge04 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w04)) + charge04) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w04))) / ((3 * da) * wc04)) : Q) < ((pt04 + xi) : Q) ∧
    ((((ka * (height + (da * w04))) / ((3 * da) * wc04)) + (ra * (1 + ((w04 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w04) - charge04) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g05 : Q := ((3 * (((j - ra) * parent04) - ra)) / ka)
def parent05 : Q := (250078174071 / 250000000000)
def debit05 : Q := parent05
def pt05 : Q := ((((ka * g05) / 3) + ra) / parent04)
theorem parentStep05 :
    (parent05 : Q) = ((min v ((down (grid * (min (g05 - xi) ((2 * g05) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent04 : Q) < (parent05 : Q) ∧
    (parent05 : Q) < (v : Q) := by decide +kernel

def area05 : Q := (((((2 * g05) - debit05) * b) - j) - (2 * xi))
theorem guards05 :
    (parent05 : Q) < (g05 : Q) ∧
    (parent05 : Q) < ((2 * parent04) : Q) ∧
    (g05 : Q) < ((2 * parent04) : Q) ∧
    (area05 : Q) > (xi : Q) ∧
    ((((2 * g05) - debit05) * b) : Q) > (ra : Q) ∧
    (((g05 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g05 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt05 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent04) * b) : Q) > ((2 * pt05) : Q) ∧
    (pt05 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw05 : Q := ((pad + pt05) + ra)
theorem raw05Price :
    (raw05 : Q) = (cap : Q) ∧
    ((cap - raw05) : Q) = (0 : Q) := by decide +kernel

def recognition05 : Q := (pad + pt05)
theorem recognition05Price :
    (recognition05 : Q) < (cap : Q) ∧
    ((cap - recognition05) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w05 : Q := 15774457808282855558377098993761922150925879891701643036905018669386597842115333142
theorem wRounded05 :
    (w05 : Q) = ((up (g05 * eb)) : Q) := by decide +kernel

def wc05 : Q := 13809409629785650438897512324566633236047279738226067926071170275674072230572368391
theorem wcRounded05 :
    (wc05 : Q) = ((up (parent04 * eb)) : Q) := by decide +kernel

def wp05 : Q := 13812473853696675423421450827614824655634899923823243106052407996350080684365159448
theorem wpRounded05 :
    (wp05 : Q) = ((up (parent05 * eb)) : Q) := by decide +kernel

def charge05 : Q := wp05
theorem rounded05 :
    (w05 : Q) > (((max wc05 wp05) + 6) : Q) ∧
    (((max w05 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w05)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w05))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w05 - 1))) - (16 * ((charge05 + mb) + da))) : Q) > ((((hiM + (3 * w05)) + charge05) + 8) : Q) ∧
    ((15 * ((loM + (da * (w05 - 1))) - (16 * ((charge05 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w05)) + charge05) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w05))) / ((3 * da) * wc05)) : Q) < ((pt05 + xi) : Q) ∧
    ((((ka * (height + (da * w05))) / ((3 * da) * wc05)) + (ra * (1 + ((w05 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w05) - charge05) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g06 : Q := ((3 * (((j - ra) * parent05) - ra)) / ka)
def parent06 : Q := (1001073137559 / 1000000000000)
def debit06 : Q := parent06
def pt06 : Q := ((((ka * g06) / 3) + ra) / parent05)
theorem parentStep06 :
    (parent06 : Q) = ((min v ((down (grid * (min (g06 - xi) ((2 * g06) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent05 : Q) < (parent06 : Q) ∧
    (parent06 : Q) < (v : Q) := by decide +kernel

def area06 : Q := (((((2 * g06) - debit06) * b) - j) - (2 * xi))
theorem guards06 :
    (parent06 : Q) < (g06 : Q) ∧
    (parent06 : Q) < ((2 * parent05) : Q) ∧
    (g06 : Q) < ((2 * parent05) : Q) ∧
    (area06 : Q) > (xi : Q) ∧
    ((((2 * g06) - debit06) * b) : Q) > (ra : Q) ∧
    (((g06 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g06 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt06 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent05) * b) : Q) > ((2 * pt06) : Q) ∧
    (pt06 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw06 : Q := ((pad + pt06) + ra)
theorem raw06Price :
    (raw06 : Q) = (cap : Q) ∧
    ((cap - raw06) : Q) = (0 : Q) := by decide +kernel

def recognition06 : Q := (pad + pt06)
theorem recognition06Price :
    (recognition06 : Q) < (cap : Q) ∧
    ((cap - recognition06) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w06 : Q := 15779707954199425927713761517434205739944942412089821950349221936141231667667886550
theorem wRounded06 :
    (w06 : Q) = ((up (g06 * eb)) : Q) := by decide +kernel

def wc06 : Q := 13812473853696675423421450827614824655634899923823243106052407996350080684365159448
theorem wcRounded06 :
    (wc06 : Q) = ((up (parent05 * eb)) : Q) := by decide +kernel

def wp06 : Q := 13822974145522649788984907650029962216684243410206980856522007086813087772911076995
theorem wpRounded06 :
    (wp06 : Q) = ((up (parent06 * eb)) : Q) := by decide +kernel

def charge06 : Q := wp06
theorem rounded06 :
    (w06 : Q) > (((max wc06 wp06) + 6) : Q) ∧
    (((max w06 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w06)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w06))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w06 - 1))) - (16 * ((charge06 + mb) + da))) : Q) > ((((hiM + (3 * w06)) + charge06) + 8) : Q) ∧
    ((15 * ((loM + (da * (w06 - 1))) - (16 * ((charge06 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w06)) + charge06) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w06))) / ((3 * da) * wc06)) : Q) < ((pt06 + xi) : Q) ∧
    ((((ka * (height + (da * w06))) / ((3 * da) * wc06)) + (ra * (1 + ((w06 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w06) - charge06) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g07 : Q := ((3 * (((j - ra) * parent06) - ra)) / ka)
def parent07 : Q := (1003678970403 / 1000000000000)
def debit07 : Q := parent07
def pt07 : Q := ((((ka * g07) / 3) + ra) / parent06)
theorem parentStep07 :
    (parent07 : Q) = ((min v ((down (grid * (min (g07 - xi) ((2 * g07) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent06 : Q) < (parent07 : Q) ∧
    (parent07 : Q) < (v : Q) := by decide +kernel

def area07 : Q := (((((2 * g07) - debit07) * b) - j) - (2 * xi))
theorem guards07 :
    (parent07 : Q) < (g07 : Q) ∧
    (parent07 : Q) < ((2 * parent06) : Q) ∧
    (g07 : Q) < ((2 * parent06) : Q) ∧
    (area07 : Q) > (xi : Q) ∧
    ((((2 * g07) - debit07) * b) : Q) > (ra : Q) ∧
    (((g07 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g07 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt07 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent06) * b) : Q) > ((2 * pt07) : Q) ∧
    (pt07 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw07 : Q := ((pad + pt07) + ra)
theorem raw07Price :
    (raw07 : Q) = (cap : Q) ∧
    ((cap - raw07) : Q) = (0 : Q) := by decide +kernel

def recognition07 : Q := (pad + pt07)
theorem recognition07Price :
    (recognition07 : Q) < (cap : Q) ∧
    ((cap - recognition07) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w07 : Q := 15797698827534297913562483689385274880632006610473742553609905778496592433173754545
theorem wRounded07 :
    (w07 : Q) = ((up (g07 * eb)) : Q) := by decide +kernel

def wc07 : Q := 13822974145522649788984907650029962216684243410206980856522007086813087772911076995
theorem wcRounded07 :
    (wc07 : Q) = ((up (parent06 * eb)) : Q) := by decide +kernel

def wp07 : Q := 13858955892189029430315289610195447525672020752324832912430410708698329389152604845
theorem wpRounded07 :
    (wp07 : Q) = ((up (parent07 * eb)) : Q) := by decide +kernel

def charge07 : Q := wp07
theorem rounded07 :
    (w07 : Q) > (((max wc07 wp07) + 6) : Q) ∧
    (((max w07 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w07)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w07))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w07 - 1))) - (16 * ((charge07 + mb) + da))) : Q) > ((((hiM + (3 * w07)) + charge07) + 8) : Q) ∧
    ((15 * ((loM + (da * (w07 - 1))) - (16 * ((charge07 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w07)) + charge07) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w07))) / ((3 * da) * wc07)) : Q) < ((pt07 + xi) : Q) ∧
    ((((ka * (height + (da * w07))) / ((3 * da) * wc07)) + (ra * (1 + ((w07 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w07) - charge07) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g08 : Q := ((3 * (((j - ra) * parent07) - ra)) / ka)
def parent08 : Q := (810086781 / 800000000)
def debit08 : Q := parent08
def pt08 : Q := ((((ka * g08) / 3) + ra) / parent07)
theorem parentStep08 :
    (parent08 : Q) = ((min v ((down (grid * (min (g08 - xi) ((2 * g08) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent07 : Q) < (parent08 : Q) ∧
    (parent08 : Q) < (v : Q) := by decide +kernel

def area08 : Q := (((((2 * g08) - debit08) * b) - j) - (2 * xi))
theorem guards08 :
    (parent08 : Q) < (g08 : Q) ∧
    (parent08 : Q) < ((2 * parent07) : Q) ∧
    (g08 : Q) < ((2 * parent07) : Q) ∧
    (area08 : Q) > (xi : Q) ∧
    ((((2 * g08) - debit08) * b) : Q) > (ra : Q) ∧
    (((g08 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g08 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt08 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent07) * b) : Q) > ((2 * pt08) : Q) ∧
    (pt08 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw08 : Q := ((pad + pt08) + ra)
theorem raw08Price :
    (raw08 : Q) = (cap : Q) ∧
    ((cap - raw08) : Q) = (0 : Q) := by decide +kernel

def recognition08 : Q := (pad + pt08)
theorem recognition08Price :
    (recognition08 : Q) < (cap : Q) ∧
    ((cap - recognition08) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w08 : Q := 15859348832826624045202436361734775540912721402139084534770756694051797405739417945
theorem wRounded08 :
    (w08 : Q) = ((up (g08 * eb)) : Q) := by decide +kernel

def wc08 : Q := 13858955892189029430315289610195447525672020752324832912430410708698329389152604845
theorem wcRounded08 :
    (wc08 : Q) = ((up (parent07 * eb)) : Q) := by decide +kernel

def wp08 : Q := 13982255902772022053606290148386922617156806500145992578616221143613640547628606117
theorem wpRounded08 :
    (wp08 : Q) = ((up (parent08 * eb)) : Q) := by decide +kernel

def charge08 : Q := wp08
theorem rounded08 :
    (w08 : Q) > (((max wc08 wp08) + 6) : Q) ∧
    (((max w08 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w08)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w08))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w08 - 1))) - (16 * ((charge08 + mb) + da))) : Q) > ((((hiM + (3 * w08)) + charge08) + 8) : Q) ∧
    ((15 * ((loM + (da * (w08 - 1))) - (16 * ((charge08 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w08)) + charge08) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w08))) / ((3 * da) * wc08)) : Q) < ((pt08 + xi) : Q) ∧
    ((((ka * (height + (da * w08))) / ((3 * da) * wc08)) + (ra * (1 + ((w08 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w08) - charge08) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g09 : Q := ((3 * (((j - ra) * parent08) - ra)) / ka)
def parent09 : Q := (521603775633 / 500000000000)
def debit09 : Q := parent09
def pt09 : Q := ((((ka * g09) / 3) + ra) / parent08)
theorem parentStep09 :
    (parent09 : Q) = ((min v ((down (grid * (min (g09 - xi) ((2 * g09) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent08 : Q) < (parent09 : Q) ∧
    (parent09 : Q) < (v : Q) := by decide +kernel

def area09 : Q := (((((2 * g09) - debit09) * b) - j) - (2 * xi))
theorem guards09 :
    (parent09 : Q) < (g09 : Q) ∧
    (parent09 : Q) < ((2 * parent08) : Q) ∧
    (g09 : Q) < ((2 * parent08) : Q) ∧
    (area09 : Q) > (xi : Q) ∧
    ((((2 * g09) - debit09) * b) : Q) > (ra : Q) ∧
    (((g09 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g09 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt09 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent08) * b) : Q) > ((2 * pt09) : Q) ∧
    (pt09 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw09 : Q := ((pad + pt09) + ra)
theorem raw09Price :
    (raw09 : Q) = (cap : Q) ∧
    ((cap - raw09) : Q) = (0 : Q) := by decide +kernel

def recognition09 : Q := (pad + pt09)
theorem recognition09Price :
    (recognition09 : Q) < (cap : Q) ∧
    ((cap - recognition09) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w09 : Q := 16070607234912144438125171772060328016567603965863136701192211967544967811802718728
theorem wRounded09 :
    (w09 : Q) = ((up (g09 * eb)) : Q) := by decide +kernel

def wc09 : Q := 13982255902772022053606290148386922617156806500145992578616221143613640547628606117
theorem wcRounded09 :
    (wc09 : Q) = ((up (parent08 * eb)) : Q) := by decide +kernel

def wp09 : Q := 14404772706943233340328229876550395233116718746370352229649565955838521522633921790
theorem wpRounded09 :
    (wp09 : Q) = ((up (parent09 * eb)) : Q) := by decide +kernel

def charge09 : Q := wp09
theorem rounded09 :
    (w09 : Q) > (((max wc09 wp09) + 6) : Q) ∧
    (((max w09 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w09)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w09))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w09 - 1))) - (16 * ((charge09 + mb) + da))) : Q) > ((((hiM + (3 * w09)) + charge09) + 8) : Q) ∧
    ((15 * ((loM + (da * (w09 - 1))) - (16 * ((charge09 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w09)) + charge09) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w09))) / ((3 * da) * wc09)) : Q) < ((pt09 + xi) : Q) ∧
    ((((ka * (height + (da * w09))) / ((3 * da) * wc09)) + (ra * (1 + ((w09 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w09) - charge09) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g10 : Q := ((3 * (((j - ra) * parent09) - ra)) / ka)
def parent10 : Q := (574031278783 / 500000000000)
def debit10 : Q := parent10
def pt10 : Q := ((((ka * g10) / 3) + ra) / parent09)
theorem parentStep10 :
    (parent10 : Q) = ((min v ((down (grid * (min (g10 - xi) ((2 * g10) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent09 : Q) < (parent10 : Q) ∧
    (parent10 : Q) < (v : Q) := by decide +kernel

def area10 : Q := (((((2 * g10) - debit10) * b) - j) - (2 * xi))
theorem guards10 :
    (parent10 : Q) < (g10 : Q) ∧
    (parent10 : Q) < ((2 * parent09) : Q) ∧
    (g10 : Q) < ((2 * parent09) : Q) ∧
    (area10 : Q) > (xi : Q) ∧
    ((((2 * g10) - debit10) * b) : Q) > (ra : Q) ∧
    (((g10 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g10 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt10 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent09) * b) : Q) > ((2 * pt10) : Q) ∧
    (pt10 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw10 : Q := ((pad + pt10) + ra)
theorem raw10Price :
    (raw10 : Q) = (cap : Q) ∧
    ((cap - raw10) : Q) = (0 : Q) := by decide +kernel

def recognition10 : Q := (pad + pt10)
theorem recognition10Price :
    (recognition10 : Q) < (cap : Q) ∧
    ((cap - recognition10) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w10 : Q := 16794534382050629239258487644838558942139253383706075996355588121332519905759270443
theorem wRounded10 :
    (w10 : Q) = ((up (g10 * eb)) : Q) := by decide +kernel

def wc10 : Q := 14404772706943233340328229876550395233116718746370352229649565955838521522633921790
theorem wcRounded10 :
    (wc10 : Q) = ((up (parent09 * eb)) : Q) := by decide +kernel

def wp10 : Q := 15852627001233585484607573687967299423641550365525672333805722641274721953004882695
theorem wpRounded10 :
    (wp10 : Q) = ((up (parent10 * eb)) : Q) := by decide +kernel

def charge10 : Q := wp10
theorem rounded10 :
    (w10 : Q) > (((max wc10 wp10) + 6) : Q) ∧
    (((max w10 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w10)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w10))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w10 - 1))) - (16 * ((charge10 + mb) + da))) : Q) > ((((hiM + (3 * w10)) + charge10) + 8) : Q) ∧
    ((15 * ((loM + (da * (w10 - 1))) - (16 * ((charge10 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w10)) + charge10) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w10))) / ((3 * da) * wc10)) : Q) < ((pt10 + xi) : Q) ∧
    ((((ka * (height + (da * w10))) / ((3 * da) * wc10)) + (ra * (1 + ((w10 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w10) - charge10) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g11 : Q := ((3 * (((j - ra) * parent10) - ra)) / ka)
def parent11 : Q := (1395931695357 / 1000000000000)
def debit11 : Q := parent11
def pt11 : Q := ((((ka * g11) / 3) + ra) / parent10)
theorem parentStep11 :
    (parent11 : Q) = ((min v ((down (grid * (min (g11 - xi) ((2 * g11) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent10 : Q) < (parent11 : Q) ∧
    (parent11 : Q) < (v : Q) := by decide +kernel

def area11 : Q := (((((2 * g11) - debit11) * b) - j) - (2 * xi))
theorem guards11 :
    (parent11 : Q) < (g11 : Q) ∧
    (parent11 : Q) < ((2 * parent10) : Q) ∧
    (g11 : Q) < ((2 * parent10) : Q) ∧
    (area11 : Q) > (xi : Q) ∧
    ((((2 * g11) - debit11) * b) : Q) > (ra : Q) ∧
    (((g11 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g11 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt11 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent10) * b) : Q) > ((2 * pt11) : Q) ∧
    (pt11 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw11 : Q := ((pad + pt11) + ra)
theorem raw11Price :
    (raw11 : Q) = (cap : Q) ∧
    ((cap - raw11) : Q) = (0 : Q) := by decide +kernel

def recognition11 : Q := (pad + pt11)
theorem recognition11Price :
    (recognition11 : Q) < (cap : Q) ∧
    ((cap - recognition11) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w11 : Q := 19275242884979411065128308015752852144435121463789504757634760970648938068214499281
theorem wRounded11 :
    (w11 : Q) = ((up (g11 * eb)) : Q) := by decide +kernel

def wc11 : Q := 15852627001233585484607573687967299423641550365525672333805722641274721953004882695
theorem wcRounded11 :
    (wc11 : Q) = ((up (parent10 * eb)) : Q) := by decide +kernel

def wp11 : Q := 19275242746884886448882934029890808933247529047494276382497624472225939085449165518
theorem wpRounded11 :
    (wp11 : Q) = ((up (parent11 * eb)) : Q) := by decide +kernel

def charge11 : Q := wp11
theorem rounded11 :
    (w11 : Q) > (((max wc11 wp11) + 6) : Q) ∧
    (((max w11 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w11)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w11))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w11 - 1))) - (16 * ((charge11 + mb) + da))) : Q) > ((((hiM + (3 * w11)) + charge11) + 8) : Q) ∧
    ((15 * ((loM + (da * (w11 - 1))) - (16 * ((charge11 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w11)) + charge11) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w11))) / ((3 * da) * wc11)) : Q) < ((pt11 + xi) : Q) ∧
    ((((ka * (height + (da * w11))) / ((3 * da) * wc11)) + (ra * (1 + ((w11 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w11) - charge11) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g12 : Q := ((3 * (((j - ra) * parent11) - ra)) / ka)
def parent12 : Q := (182062296447 / 100000000000)
def debit12 : Q := parent12
def pt12 : Q := ((((ka * g12) / 3) + ra) / parent11)
theorem parentStep12 :
    (parent12 : Q) = ((min v ((down (grid * (min (g12 - xi) ((2 * g12) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent11 : Q) < (parent12 : Q) ∧
    (parent12 : Q) < (v : Q) := by decide +kernel

def area12 : Q := (((((2 * g12) - debit12) * b) - j) - (2 * xi))
theorem guards12 :
    (parent12 : Q) < (g12 : Q) ∧
    (parent12 : Q) < ((2 * parent11) : Q) ∧
    (g12 : Q) < ((2 * parent11) : Q) ∧
    (area12 : Q) > (xi : Q) ∧
    ((((2 * g12) - debit12) * b) : Q) > (ra : Q) ∧
    (((g12 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g12 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt12 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent11) * b) : Q) > ((2 * pt12) : Q) ∧
    (pt12 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw12 : Q := ((pad + pt12) + ra)
theorem raw12Price :
    (raw12 : Q) = (cap : Q) ∧
    ((cap - raw12) : Q) = (0 : Q) := by decide +kernel

def recognition12 : Q := (pad + pt12)
theorem recognition12Price :
    (recognition12 : Q) < (cap : Q) ∧
    ((cap - recognition12) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w12 : Q := 25139446220893564259512342628572036824711557274677039141438805817725708819104150792
theorem wRounded12 :
    (w12 : Q) = ((up (g12 * eb)) : Q) := by decide +kernel

def wc12 : Q := 19275242746884886448882934029890808933247529047494276382497624472225939085449165518
theorem wcRounded12 :
    (wc12 : Q) = ((up (parent11 * eb)) : Q) := by decide +kernel

def wp12 : Q := 25139446082809693330189424457916347847506491710679043899886458281970123753595813431
theorem wpRounded12 :
    (wp12 : Q) = ((up (parent12 * eb)) : Q) := by decide +kernel

def charge12 : Q := wp12
theorem rounded12 :
    (w12 : Q) > (((max wc12 wp12) + 6) : Q) ∧
    (((max w12 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w12)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w12))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w12 - 1))) - (16 * ((charge12 + mb) + da))) : Q) > ((((hiM + (3 * w12)) + charge12) + 8) : Q) ∧
    ((15 * ((loM + (da * (w12 - 1))) - (16 * ((charge12 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w12)) + charge12) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w12))) / ((3 * da) * wc12)) : Q) < ((pt12 + xi) : Q) ∧
    ((((ka * (height + (da * w12))) / ((3 * da) * wc12)) + (ra * (1 + ((w12 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w12) - charge12) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g13 : Q := ((3 * (((j - ra) * parent12) - ra)) / ka)
def parent13 : Q := (2548275772189 / 1000000000000)
def debit13 : Q := parent13
def pt13 : Q := ((((ka * g13) / 3) + ra) / parent12)
theorem parentStep13 :
    (parent13 : Q) = ((min v ((down (grid * (min (g13 - xi) ((2 * g13) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent12 : Q) < (parent13 : Q) ∧
    (parent13 : Q) < (v : Q) := by decide +kernel

def area13 : Q := (((((2 * g13) - debit13) * b) - j) - (2 * xi))
theorem guards13 :
    (parent13 : Q) < (g13 : Q) ∧
    (parent13 : Q) < ((2 * parent12) : Q) ∧
    (g13 : Q) < ((2 * parent12) : Q) ∧
    (area13 : Q) > (xi : Q) ∧
    ((((2 * g13) - debit13) * b) : Q) > (ra : Q) ∧
    (((g13 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g13 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt13 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent12) * b) : Q) > ((2 * pt13) : Q) ∧
    (pt13 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw13 : Q := ((pad + pt13) + ra)
theorem raw13Price :
    (raw13 : Q) = (cap : Q) ∧
    ((cap - raw13) : Q) = (0 : Q) := by decide +kernel

def recognition13 : Q := (pad + pt13)
theorem recognition13Price :
    (recognition13 : Q) < (cap : Q) ∧
    ((cap - recognition13) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w13 : Q := 35186989772547851185855728756897810166774873332545208661048833542945367157158292354
theorem wRounded13 :
    (w13 : Q) = ((up (g13 * eb)) : Q) := by decide +kernel

def wc13 : Q := 25139446082809693330189424457916347847506491710679043899886458281970123753595813431
theorem wcRounded13 :
    (wc13 : Q) = ((up (parent12 * eb)) : Q) := by decide +kernel

def wp13 : Q := 35186989634465424320289958248380076825358936357073362765569793168935305495258308217
theorem wpRounded13 :
    (wp13 : Q) = ((up (parent13 * eb)) : Q) := by decide +kernel

def charge13 : Q := wp13
theorem rounded13 :
    (w13 : Q) > (((max wc13 wp13) + 6) : Q) ∧
    (((max w13 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w13)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w13))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w13 - 1))) - (16 * ((charge13 + mb) + da))) : Q) > ((((hiM + (3 * w13)) + charge13) + 8) : Q) ∧
    ((15 * ((loM + (da * (w13 - 1))) - (16 * ((charge13 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w13)) + charge13) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w13))) / ((3 * da) * wc13)) : Q) < ((pt13 + xi) : Q) ∧
    ((((ka * (height + (da * w13))) / ((3 * da) * wc13)) + (ra * (1 + ((w13 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w13) - charge13) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g14 : Q := ((3 * (((j - ra) * parent13) - ra)) / ka)
def parent14 : Q := (3795013454569 / 1000000000000)
def debit14 : Q := parent14
def pt14 : Q := ((((ka * g14) / 3) + ra) / parent13)
theorem parentStep14 :
    (parent14 : Q) = ((min v ((down (grid * (min (g14 - xi) ((2 * g14) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent13 : Q) < (parent14 : Q) ∧
    (parent14 : Q) < (v : Q) := by decide +kernel

def area14 : Q := (((((2 * g14) - debit14) * b) - j) - (2 * xi))
theorem guards14 :
    (parent14 : Q) < (g14 : Q) ∧
    (parent14 : Q) < ((2 * parent13) : Q) ∧
    (g14 : Q) < ((2 * parent13) : Q) ∧
    (area14 : Q) > (xi : Q) ∧
    ((((2 * g14) - debit14) * b) : Q) > (ra : Q) ∧
    (((g14 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g14 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt14 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent13) * b) : Q) > ((2 * pt14) : Q) ∧
    (pt14 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw14 : Q := ((pad + pt14) + ra)
theorem raw14Price :
    (raw14 : Q) = (cap : Q) ∧
    ((cap - raw14) : Q) = (0 : Q) := by decide +kernel

def recognition14 : Q := (pad + pt14)
theorem recognition14Price :
    (recognition14 : Q) < (cap : Q) ∧
    ((cap - recognition14) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w14 : Q := 52402138299876919977209700973310403637373749882563945171384709740427460921095569755
theorem wRounded14 :
    (w14 : Q) = ((up (g14 * eb)) : Q) := by decide +kernel

def wc14 : Q := 35186989634465424320289958248380076825358936357073362765569793168935305495258308217
theorem wcRounded14 :
    (wc14 : Q) = ((up (parent13 * eb)) : Q) := by decide +kernel

def wp14 : Q := 52402138161784563865779570972318341606612766949856862506799287440673012919475499481
theorem wpRounded14 :
    (wp14 : Q) = ((up (parent14 * eb)) : Q) := by decide +kernel

def charge14 : Q := wp14
theorem rounded14 :
    (w14 : Q) > (((max wc14 wp14) + 6) : Q) ∧
    (((max w14 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w14)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w14))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w14 - 1))) - (16 * ((charge14 + mb) + da))) : Q) > ((((hiM + (3 * w14)) + charge14) + 8) : Q) ∧
    ((15 * ((loM + (da * (w14 - 1))) - (16 * ((charge14 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w14)) + charge14) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w14))) / ((3 * da) * wc14)) : Q) < ((pt14 + xi) : Q) ∧
    ((((ka * (height + (da * w14))) / ((3 * da) * wc14)) + (ra * (1 + ((w14 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w14) - charge14) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g15 : Q := ((3 * (((j - ra) * parent14) - ra)) / ka)
def parent15 : Q := (5931135011689 / 1000000000000)
def debit15 : Q := parent15
def pt15 : Q := ((((ka * g15) / 3) + ra) / parent14)
theorem parentStep15 :
    (parent15 : Q) = ((min v ((down (grid * (min (g15 - xi) ((2 * g15) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent14 : Q) < (parent15 : Q) ∧
    (parent15 : Q) < (v : Q) := by decide +kernel

def area15 : Q := (((((2 * g15) - debit15) * b) - j) - (2 * xi))
theorem guards15 :
    (parent15 : Q) < (g15 : Q) ∧
    (parent15 : Q) < ((2 * parent14) : Q) ∧
    (g15 : Q) < ((2 * parent14) : Q) ∧
    (area15 : Q) > (xi : Q) ∧
    ((((2 * g15) - debit15) * b) : Q) > (ra : Q) ∧
    (((g15 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g15 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt15 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent14) * b) : Q) > ((2 * pt15) : Q) ∧
    (pt15 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw15 : Q := ((pad + pt15) + ra)
theorem raw15Price :
    (raw15 : Q) = (cap : Q) ∧
    ((cap - raw15) : Q) = (0 : Q) := by decide +kernel

def recognition15 : Q := (pad + pt15)
theorem recognition15Price :
    (recognition15 : Q) < (cap : Q) ∧
    ((cap - recognition15) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w15 : Q := 81898038197617795853554048461281494137857931964134562662073184786756003720891008155
theorem wRounded15 :
    (w15 : Q) = ((up (g15 * eb)) : Q) := by decide +kernel

def wc15 : Q := 52402138161784563865779570972318341606612766949856862506799287440673012919475499481
theorem wcRounded15 :
    (wc15 : Q) = ((up (parent14 * eb)) : Q) := by decide +kernel

def wp15 : Q := 81898038059531131907625397485760771421752232239611684637996756097242770712150689543
theorem wpRounded15 :
    (wp15 : Q) = ((up (parent15 * eb)) : Q) := by decide +kernel

def charge15 : Q := wp15
theorem rounded15 :
    (w15 : Q) > (((max wc15 wp15) + 6) : Q) ∧
    (((max w15 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w15)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w15))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w15 - 1))) - (16 * ((charge15 + mb) + da))) : Q) > ((((hiM + (3 * w15)) + charge15) + 8) : Q) ∧
    ((15 * ((loM + (da * (w15 - 1))) - (16 * ((charge15 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w15)) + charge15) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w15))) / ((3 * da) * wc15)) : Q) < ((pt15 + xi) : Q) ∧
    ((((ka * (height + (da * w15))) / ((3 * da) * wc15)) + (ra * (1 + ((w15 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w15) - charge15) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g16 : Q := ((3 * (((j - ra) * parent15) - ra)) / ka)
def parent16 : Q := (299721850929 / 31250000000)
def debit16 : Q := parent16
def pt16 : Q := ((((ka * g16) / 3) + ra) / parent15)
theorem parentStep16 :
    (parent16 : Q) = ((min v ((down (grid * (min (g16 - xi) ((2 * g16) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent15 : Q) < (parent16 : Q) ∧
    (parent16 : Q) < (v : Q) := by decide +kernel

def area16 : Q := (((((2 * g16) - debit16) * b) - j) - (2 * xi))
theorem guards16 :
    (parent16 : Q) < (g16 : Q) ∧
    (parent16 : Q) < ((2 * parent15) : Q) ∧
    (g16 : Q) < ((2 * parent15) : Q) ∧
    (area16 : Q) > (xi : Q) ∧
    ((((2 * g16) - debit16) * b) : Q) > (ra : Q) ∧
    (((g16 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g16 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt16 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent15) * b) : Q) > ((2 * pt16) : Q) ∧
    (pt16 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw16 : Q := ((pad + pt16) + ra)
theorem raw16Price :
    (raw16 : Q) = (cap : Q) ∧
    ((cap - raw16) : Q) = (0 : Q) := by decide +kernel

def recognition16 : Q := (pad + pt16)
theorem recognition16Price :
    (recognition16 : Q) < (cap : Q) ∧
    ((cap - recognition16) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w16 : Q := 132435395420942415637033069520976342044728744694894168796894994147587774447368114360
theorem wRounded16 :
    (w16 : Q) = ((up (g16 * eb)) : Q) := by decide +kernel

def wc16 : Q := 81898038059531131907625397485760771421752232239611684637996756097242770712150689543
theorem wcRounded16 :
    (wc16 : Q) = ((up (parent15 * eb)) : Q) := by decide +kernel

def wp16 : Q := 132435395282853304061834647482558526859972044067651633920748590113965970391801361556
theorem wpRounded16 :
    (wp16 : Q) = ((up (parent16 * eb)) : Q) := by decide +kernel

def charge16 : Q := wp16
theorem rounded16 :
    (w16 : Q) > (((max wc16 wp16) + 6) : Q) ∧
    (((max w16 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w16)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w16))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w16 - 1))) - (16 * ((charge16 + mb) + da))) : Q) > ((((hiM + (3 * w16)) + charge16) + 8) : Q) ∧
    ((15 * ((loM + (da * (w16 - 1))) - (16 * ((charge16 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w16)) + charge16) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w16))) / ((3 * da) * wc16)) : Q) < ((pt16 + xi) : Q) ∧
    ((((ka * (height + (da * w16))) / ((3 * da) * wc16)) + (ra * (1 + ((w16 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w16) - charge16) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g17 : Q := ((3 * (((j - ra) * parent16) - ra)) / ka)
def parent17 : Q := (7930984026983 / 500000000000)
def debit17 : Q := parent17
def pt17 : Q := ((((ka * g17) / 3) + ra) / parent16)
theorem parentStep17 :
    (parent17 : Q) = ((min v ((down (grid * (min (g17 - xi) ((2 * g17) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent16 : Q) < (parent17 : Q) ∧
    (parent17 : Q) < (v : Q) := by decide +kernel

def area17 : Q := (((((2 * g17) - debit17) * b) - j) - (2 * xi))
theorem guards17 :
    (parent17 : Q) < (g17 : Q) ∧
    (parent17 : Q) < ((2 * parent16) : Q) ∧
    (g17 : Q) < ((2 * parent16) : Q) ∧
    (area17 : Q) > (xi : Q) ∧
    ((((2 * g17) - debit17) * b) : Q) > (ra : Q) ∧
    (((g17 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g17 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt17 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent16) * b) : Q) > ((2 * pt17) : Q) ∧
    (pt17 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw17 : Q := ((pad + pt17) + ra)
theorem raw17Price :
    (raw17 : Q) = (cap : Q) ∧
    ((cap - raw17) : Q) = (0 : Q) := by decide +kernel

def recognition17 : Q := (pad + pt17)
theorem recognition17Price :
    (recognition17 : Q) < (cap : Q) ∧
    ((cap - recognition17) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w17 : Q := 219024530994762292624885310724291438880779099853217654359997671285332450503286570614
theorem wRounded17 :
    (w17 : Q) = ((up (g17 * eb)) : Q) := by decide +kernel

def wc17 : Q := 132435395282853304061834647482558526859972044067651633920748590113965970391801361556
theorem wcRounded17 :
    (wc17 : Q) = ((up (parent16 * eb)) : Q) := by decide +kernel

def wp17 : Q := 219024530856673586094319641616120307801606930944344787867488107606610567285621367909
theorem wpRounded17 :
    (wp17 : Q) = ((up (parent17 * eb)) : Q) := by decide +kernel

def charge17 : Q := wp17
theorem rounded17 :
    (w17 : Q) > (((max wc17 wp17) + 6) : Q) ∧
    (((max w17 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w17)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w17))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w17 - 1))) - (16 * ((charge17 + mb) + da))) : Q) > ((((hiM + (3 * w17)) + charge17) + 8) : Q) ∧
    ((15 * ((loM + (da * (w17 - 1))) - (16 * ((charge17 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w17)) + charge17) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w17))) / ((3 * da) * wc17)) : Q) < ((pt17 + xi) : Q) ∧
    ((((ka * (height + (da * w17))) / ((3 * da) * wc17)) + (ra * (1 + ((w17 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w17) - charge17) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g18 : Q := ((3 * (((j - ra) * parent17) - ra)) / ka)
def parent18 : Q := (13303139800663 / 500000000000)
def debit18 : Q := parent18
def pt18 : Q := ((((ka * g18) / 3) + ra) / parent17)
theorem parentStep18 :
    (parent18 : Q) = ((min v ((down (grid * (min (g18 - xi) ((2 * g18) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent17 : Q) < (parent18 : Q) ∧
    (parent18 : Q) < (v : Q) := by decide +kernel

def area18 : Q := (((((2 * g18) - debit18) * b) - j) - (2 * xi))
theorem guards18 :
    (parent18 : Q) < (g18 : Q) ∧
    (parent18 : Q) < ((2 * parent17) : Q) ∧
    (g18 : Q) < ((2 * parent17) : Q) ∧
    (area18 : Q) > (xi : Q) ∧
    ((((2 * g18) - debit18) * b) : Q) > (ra : Q) ∧
    (((g18 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g18 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt18 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent17) * b) : Q) > ((2 * pt18) : Q) ∧
    (pt18 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw18 : Q := ((pad + pt18) + ra)
theorem raw18Price :
    (raw18 : Q) = (cap : Q) ∧
    ((cap - raw18) : Q) = (0 : Q) := by decide +kernel

def recognition18 : Q := (pad + pt18)
theorem recognition18Price :
    (recognition18 : Q) < (cap : Q) ∧
    ((cap - recognition18) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w18 : Q := 367383661969686656039299633457526302713407434257869970338069949809147860396835633701
theorem wRounded18 :
    (w18 : Q) = ((up (g18 * eb)) : Q) := by decide +kernel

def wc18 : Q := 219024530856673586094319641616120307801606930944344787867488107606610567285621367909
theorem wcRounded18 :
    (wc18 : Q) = ((up (parent17 * eb)) : Q) := by decide +kernel

def wp18 : Q := 367383661831601525805113311927789517031903089579072289328352091208027140016284747796
theorem wpRounded18 :
    (wp18 : Q) = ((up (parent18 * eb)) : Q) := by decide +kernel

def charge18 : Q := wp18
theorem rounded18 :
    (w18 : Q) > (((max wc18 wp18) + 6) : Q) ∧
    (((max w18 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w18)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w18))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w18 - 1))) - (16 * ((charge18 + mb) + da))) : Q) > ((((hiM + (3 * w18)) + charge18) + 8) : Q) ∧
    ((15 * ((loM + (da * (w18 - 1))) - (16 * ((charge18 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w18)) + charge18) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w18))) / ((3 * da) * wc18)) : Q) < ((pt18 + xi) : Q) ∧
    ((((ka * (height + (da * w18))) / ((3 * da) * wc18)) + (ra * (1 + ((w18 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w18) - charge18) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g19 : Q := ((3 * (((j - ra) * parent18) - ra)) / ka)
def parent19 : Q := (22507624367501 / 500000000000)
def debit19 : Q := parent19
def pt19 : Q := ((((ka * g19) / 3) + ra) / parent18)
theorem parentStep19 :
    (parent19 : Q) = ((min v ((down (grid * (min (g19 - xi) ((2 * g19) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent18 : Q) < (parent19 : Q) ∧
    (parent19 : Q) < (v : Q) := by decide +kernel

def area19 : Q := (((((2 * g19) - debit19) * b) - j) - (2 * xi))
theorem guards19 :
    (parent19 : Q) < (g19 : Q) ∧
    (parent19 : Q) < ((2 * parent18) : Q) ∧
    (g19 : Q) < ((2 * parent18) : Q) ∧
    (area19 : Q) > (xi : Q) ∧
    ((((2 * g19) - debit19) * b) : Q) > (ra : Q) ∧
    (((g19 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g19 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt19 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent18) * b) : Q) > ((2 * pt19) : Q) ∧
    (pt19 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw19 : Q := ((pad + pt19) + ra)
theorem raw19Price :
    (raw19 : Q) = (cap : Q) ∧
    ((cap - raw19) : Q) = (0 : Q) := by decide +kernel

def recognition19 : Q := (pad + pt19)
theorem recognition19Price :
    (recognition19 : Q) < (cap : Q) ∧
    ((cap - recognition19) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w19 : Q := 621577581308107876957114940358551196689311452453094826015693019005222906985261117534
theorem wRounded19 :
    (w19 : Q) = ((up (g19 * eb)) : Q) := by decide +kernel

def wc19 : Q := 367383661831601525805113311927789517031903089579072289328352091208027140016284747796
theorem wcRounded19 :
    (wc19 : Q) = ((up (parent18 * eb)) : Q) := by decide +kernel

def wp19 : Q := 621577581170017895407478028045318362712853695557410640777137706554618047453531323333
theorem wpRounded19 :
    (wp19 : Q) = ((up (parent19 * eb)) : Q) := by decide +kernel

def charge19 : Q := wp19
theorem rounded19 :
    (w19 : Q) > (((max wc19 wp19) + 6) : Q) ∧
    (((max w19 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w19)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w19))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w19 - 1))) - (16 * ((charge19 + mb) + da))) : Q) > ((((hiM + (3 * w19)) + charge19) + 8) : Q) ∧
    ((15 * ((loM + (da * (w19 - 1))) - (16 * ((charge19 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w19)) + charge19) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w19))) / ((3 * da) * wc19)) : Q) < ((pt19 + xi) : Q) ∧
    ((((ka * (height + (da * w19))) / ((3 * da) * wc19)) + (ra * (1 + ((w19 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w19) - charge19) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g20 : Q := ((3 * (((j - ra) * parent19) - ra)) / ka)
def parent20 : Q := (38278301859067 / 500000000000)
def debit20 : Q := parent20
def pt20 : Q := ((((ka * g20) / 3) + ra) / parent19)
theorem parentStep20 :
    (parent20 : Q) = ((min v ((down (grid * (min (g20 - xi) ((2 * g20) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent19 : Q) < (parent20 : Q) ∧
    (parent20 : Q) < (v : Q) := by decide +kernel

def area20 : Q := (((((2 * g20) - debit20) * b) - j) - (2 * xi))
theorem guards20 :
    (parent20 : Q) < (g20 : Q) ∧
    (parent20 : Q) < ((2 * parent19) : Q) ∧
    (g20 : Q) < ((2 * parent19) : Q) ∧
    (area20 : Q) > (xi : Q) ∧
    ((((2 * g20) - debit20) * b) : Q) > (ra : Q) ∧
    (((g20 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g20 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt20 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent19) * b) : Q) > ((2 * pt20) : Q) ∧
    (pt20 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw20 : Q := ((pad + pt20) + ra)
theorem raw20Price :
    (raw20 : Q) = (cap : Q) ∧
    ((cap - raw20) : Q) = (0 : Q) := by decide +kernel

def recognition20 : Q := (pad + pt20)
theorem recognition20Price :
    (recognition20 : Q) < (cap : Q) ∧
    ((cap - recognition20) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w20 : Q := 1057105534350284592535727810068557910220112341112693513706860669256580747482542036137
theorem wRounded20 :
    (w20 : Q) = ((up (g20 * eb)) : Q) := by decide +kernel

def wc20 : Q := 621577581170017895407478028045318362712853695557410640777137706554618047453531323333
theorem wcRounded20 :
    (wc20 : Q) = ((up (parent19 * eb)) : Q) := by decide +kernel

def wp20 : Q := 1057105534212199571587839311884654288281826843663834356588925073106523701724093612543
theorem wpRounded20 :
    (wp20 : Q) = ((up (parent20 * eb)) : Q) := by decide +kernel

def charge20 : Q := wp20
theorem rounded20 :
    (w20 : Q) > (((max wc20 wp20) + 6) : Q) ∧
    (((max w20 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w20)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w20))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w20 - 1))) - (16 * ((charge20 + mb) + da))) : Q) > ((((hiM + (3 * w20)) + charge20) + 8) : Q) ∧
    ((15 * ((loM + (da * (w20 - 1))) - (16 * ((charge20 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w20)) + charge20) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w20))) / ((3 * da) * wc20)) : Q) < ((pt20 + xi) : Q) ∧
    ((((ka * (height + (da * w20))) / ((3 * da) * wc20)) + (ra * (1 + ((w20 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w20) - charge20) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g21 : Q := ((3 * (((j - ra) * parent20) - ra)) / ka)
def parent21 : Q := (130598580047597 / 1000000000000)
def debit21 : Q := parent21
def pt21 : Q := ((((ka * g21) / 3) + ra) / parent20)
theorem parentStep21 :
    (parent21 : Q) = ((min v ((down (grid * (min (g21 - xi) ((2 * g21) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent20 : Q) < (parent21 : Q) ∧
    (parent21 : Q) < (v : Q) := by decide +kernel

def area21 : Q := (((((2 * g21) - debit21) * b) - j) - (2 * xi))
theorem guards21 :
    (parent21 : Q) < (g21 : Q) ∧
    (parent21 : Q) < ((2 * parent20) : Q) ∧
    (g21 : Q) < ((2 * parent20) : Q) ∧
    (area21 : Q) > (xi : Q) ∧
    ((((2 * g21) - debit21) * b) : Q) > (ra : Q) ∧
    (((g21 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g21 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt21 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent20) * b) : Q) > ((2 * pt21) : Q) ∧
    (pt21 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw21 : Q := ((pad + pt21) + ra)
theorem raw21Price :
    (raw21 : Q) = (cap : Q) ∧
    ((cap - raw21) : Q) = (0 : Q) := by decide +kernel

def recognition21 : Q := (pad + pt21)
theorem recognition21Price :
    (recognition21 : Q) < (cap : Q) ∧
    ((cap - recognition21) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w21 : Q := 1803325579168026940617638099043165186087669009322565657902891952136715055081917983384
theorem wRounded21 :
    (w21 : Q) = ((up (g21 * eb)) : Q) := by decide +kernel

def wc21 : Q := 1057105534212199571587839311884654288281826843663834356588925073106523701724093612543
theorem wcRounded21 :
    (wc21 : Q) = ((up (parent20 * eb)) : Q) := by decide +kernel

def wp21 : Q := 1803325579029941068137395325435209121441851965795895580668921598004758753789166472322
theorem wpRounded21 :
    (wp21 : Q) = ((up (parent21 * eb)) : Q) := by decide +kernel

def charge21 : Q := wp21
theorem rounded21 :
    (w21 : Q) > (((max wc21 wp21) + 6) : Q) ∧
    (((max w21 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w21)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w21))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w21 - 1))) - (16 * ((charge21 + mb) + da))) : Q) > ((((hiM + (3 * w21)) + charge21) + 8) : Q) ∧
    ((15 * ((loM + (da * (w21 - 1))) - (16 * ((charge21 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w21)) + charge21) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w21))) / ((3 * da) * wc21)) : Q) < ((pt21 + xi) : Q) ∧
    ((((ka * (height + (da * w21))) / ((3 * da) * wc21)) + (ra * (1 + ((w21 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w21) - charge21) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g22 : Q := ((3 * (((j - ra) * parent21) - ra)) / ka)
def parent22 : Q := (223192420963947 / 1000000000000)
def debit22 : Q := parent22
def pt22 : Q := ((((ka * g22) / 3) + ra) / parent21)
theorem parentStep22 :
    (parent22 : Q) = ((min v ((down (grid * (min (g22 - xi) ((2 * g22) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent21 : Q) < (parent22 : Q) ∧
    (parent22 : Q) < (v : Q) := by decide +kernel

def area22 : Q := (((((2 * g22) - debit22) * b) - j) - (2 * xi))
theorem guards22 :
    (parent22 : Q) < (g22 : Q) ∧
    (parent22 : Q) < ((2 * parent21) : Q) ∧
    (g22 : Q) < ((2 * parent21) : Q) ∧
    (area22 : Q) > (xi : Q) ∧
    ((((2 * g22) - debit22) * b) : Q) > (ra : Q) ∧
    (((g22 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g22 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt22 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent21) * b) : Q) > ((2 * pt22) : Q) ∧
    (pt22 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw22 : Q := ((pad + pt22) + ra)
theorem raw22Price :
    (raw22 : Q) = (cap : Q) ∧
    ((cap - raw22) : Q) = (0 : Q) := by decide +kernel

def recognition22 : Q := (pad + pt22)
theorem recognition22Price :
    (recognition22 : Q) < (cap : Q) ∧
    ((cap - recognition22) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w22 : Q := 3081875787939268248943402400731161557491942426366252587549144602258673144132213095527
theorem wRounded22 :
    (w22 : Q) = ((up (g22 * eb)) : Q) := by decide +kernel

def wc22 : Q := 1803325579029941068137395325435209121441851965795895580668921598004758753789166472322
theorem wcRounded22 :
    (wc22 : Q) = ((up (parent21 * eb)) : Q) := by decide +kernel

def wp22 : Q := 3081875787801184664581894929549044375721608086114187899401976545994438589964639183769
theorem wpRounded22 :
    (wp22 : Q) = ((up (parent22 * eb)) : Q) := by decide +kernel

def charge22 : Q := wp22
theorem rounded22 :
    (w22 : Q) > (((max wc22 wp22) + 6) : Q) ∧
    (((max w22 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w22)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w22))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w22 - 1))) - (16 * ((charge22 + mb) + da))) : Q) > ((((hiM + (3 * w22)) + charge22) + 8) : Q) ∧
    ((15 * ((loM + (da * (w22 - 1))) - (16 * ((charge22 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w22)) + charge22) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w22))) / ((3 * da) * wc22)) : Q) < ((pt22 + xi) : Q) ∧
    ((((ka * (height + (da * w22))) / ((3 * da) * wc22)) + (ra * (1 + ((w22 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w22) - charge22) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g23 : Q := ((3 * (((j - ra) * parent22) - ra)) / ka)
def parent23 : Q := (76367965451483 / 200000000000)
def debit23 : Q := parent23
def pt23 : Q := ((((ka * g23) / 3) + ra) / parent22)
theorem parentStep23 :
    (parent23 : Q) = ((min v ((down (grid * (min (g23 - xi) ((2 * g23) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent22 : Q) < (parent23 : Q) ∧
    (parent23 : Q) < (v : Q) := by decide +kernel

def area23 : Q := (((((2 * g23) - debit23) * b) - j) - (2 * xi))
theorem guards23 :
    (parent23 : Q) < (g23 : Q) ∧
    (parent23 : Q) < ((2 * parent22) : Q) ∧
    (g23 : Q) < ((2 * parent22) : Q) ∧
    (area23 : Q) > (xi : Q) ∧
    ((((2 * g23) - debit23) * b) : Q) > (ra : Q) ∧
    (((g23 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g23 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt23 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent22) * b) : Q) > ((2 * pt23) : Q) ∧
    (pt23 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw23 : Q := ((pad + pt23) + ra)
theorem raw23Price :
    (raw23 : Q) = (cap : Q) ∧
    ((cap - raw23) : Q) = (0 : Q) := by decide +kernel

def recognition23 : Q := (pad + pt23)
theorem recognition23Price :
    (recognition23 : Q) < (cap : Q) ∧
    ((cap - recognition23) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w23 : Q := 5272503938042430203913283837751194575922878495006505051658069762278606051985877011286
theorem wRounded23 :
    (w23 : Q) = ((up (g23 * eb)) : Q) := by decide +kernel

def wc23 : Q := 3081875787801184664581894929549044375721608086114187899401976545994438589964639183769
theorem wcRounded23 :
    (wc23 : Q) = ((up (parent22 * eb)) : Q) := by decide +kernel

def wp23 : Q := 5272503937904341756788914310948056356193830459636783655846059248801068118878485934670
theorem wpRounded23 :
    (wp23 : Q) = ((up (parent23 * eb)) : Q) := by decide +kernel

def charge23 : Q := wp23
theorem rounded23 :
    (w23 : Q) > (((max wc23 wp23) + 6) : Q) ∧
    (((max w23 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w23)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w23))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w23 - 1))) - (16 * ((charge23 + mb) + da))) : Q) > ((((hiM + (3 * w23)) + charge23) + 8) : Q) ∧
    ((15 * ((loM + (da * (w23 - 1))) - (16 * ((charge23 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w23)) + charge23) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w23))) / ((3 * da) * wc23)) : Q) < ((pt23 + xi) : Q) ∧
    ((((ka * (height + (da * w23))) / ((3 * da) * wc23)) + (ra * (1 + ((w23 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w23) - charge23) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g24 : Q := ((3 * (((j - ra) * parent23) - ra)) / ka)
def parent24 : Q := (32683067872151 / 50000000000)
def debit24 : Q := parent24
def pt24 : Q := ((((ka * g24) / 3) + ra) / parent23)
theorem parentStep24 :
    (parent24 : Q) = ((min v ((down (grid * (min (g24 - xi) ((2 * g24) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent23 : Q) < (parent24 : Q) ∧
    (parent24 : Q) < (v : Q) := by decide +kernel

def area24 : Q := (((((2 * g24) - debit24) * b) - j) - (2 * xi))
theorem guards24 :
    (parent24 : Q) < (g24 : Q) ∧
    (parent24 : Q) < ((2 * parent23) : Q) ∧
    (g24 : Q) < ((2 * parent23) : Q) ∧
    (area24 : Q) > (xi : Q) ∧
    ((((2 * g24) - debit24) * b) : Q) > (ra : Q) ∧
    (((g24 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g24 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt24 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent23) * b) : Q) > ((2 * pt24) : Q) ∧
    (pt24 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw24 : Q := ((pad + pt24) + ra)
theorem raw24Price :
    (raw24 : Q) = (cap : Q) ∧
    ((cap - raw24) : Q) = (0 : Q) := by decide +kernel

def recognition24 : Q := (pad + pt24)
theorem recognition24Price :
    (recognition24 : Q) < (cap : Q) ∧
    ((cap - recognition24) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w24 : Q := 9025858056717479125747113725241029283787928834665871895725082002635077352183579174809
theorem wRounded24 :
    (w24 : Q) = ((up (g24 * eb)) : Q) := by decide +kernel

def wc24 : Q := 5272503937904341756788914310948056356193830459636783655846059248801068118878485934670
theorem wcRounded24 :
    (wc24 : Q) = ((up (parent23 * eb)) : Q) := by decide +kernel

def wp24 : Q := 9025858056579386654369095868329184214176761466275212430846848668303493726672083880176
theorem wpRounded24 :
    (wp24 : Q) = ((up (parent24 * eb)) : Q) := by decide +kernel

def charge24 : Q := wp24
theorem rounded24 :
    (w24 : Q) > (((max wc24 wp24) + 6) : Q) ∧
    (((max w24 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w24)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w24))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w24 - 1))) - (16 * ((charge24 + mb) + da))) : Q) > ((((hiM + (3 * w24)) + charge24) + 8) : Q) ∧
    ((15 * ((loM + (da * (w24 - 1))) - (16 * ((charge24 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w24)) + charge24) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w24))) / ((3 * da) * wc24)) : Q) < ((pt24 + xi) : Q) ∧
    ((((ka * (height + (da * w24))) / ((3 * da) * wc24)) + (ra * (1 + ((w24 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w24) - charge24) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g25 : Q := ((3 * (((j - ra) * parent24) - ra)) / ka)
def parent25 : Q := (279847977622371 / 250000000000)
def debit25 : Q := parent25
def pt25 : Q := ((((ka * g25) / 3) + ra) / parent24)
theorem parentStep25 :
    (parent25 : Q) = ((min v ((down (grid * (min (g25 - xi) ((2 * g25) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent24 : Q) < (parent25 : Q) ∧
    (parent25 : Q) < (v : Q) := by decide +kernel

def area25 : Q := (((((2 * g25) - debit25) * b) - j) - (2 * xi))
theorem guards25 :
    (parent25 : Q) < (g25 : Q) ∧
    (parent25 : Q) < ((2 * parent24) : Q) ∧
    (g25 : Q) < ((2 * parent24) : Q) ∧
    (area25 : Q) > (xi : Q) ∧
    ((((2 * g25) - debit25) * b) : Q) > (ra : Q) ∧
    (((g25 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g25 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt25 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent24) * b) : Q) > ((2 * pt25) : Q) ∧
    (pt25 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw25 : Q := ((pad + pt25) + ra)
theorem raw25Price :
    (raw25 : Q) = (cap : Q) ∧
    ((cap - raw25) : Q) = (0 : Q) := by decide +kernel

def recognition25 : Q := (pad + pt25)
theorem recognition25Price :
    (recognition25 : Q) < (cap : Q) ∧
    ((cap - recognition25) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w25 : Q := 15456738231206037223618542729557999956271782989167646300184722155008699552192379825820
theorem wRounded25 :
    (w25 : Q) = ((up (g25 * eb)) : Q) := by decide +kernel

def wc25 : Q := 9025858056579386654369095868329184214176761466275212430846848668303493726672083880176
theorem wcRounded25 :
    (wc25 : Q) = ((up (parent24 * eb)) : Q) := by decide +kernel

def wp25 : Q := 15456738231067951332943355815706803446219306549119181525654840156473003634828116619589
theorem wpRounded25 :
    (wp25 : Q) = ((up (parent25 * eb)) : Q) := by decide +kernel

def charge25 : Q := wp25
theorem rounded25 :
    (w25 : Q) > (((max wc25 wp25) + 6) : Q) ∧
    (((max w25 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w25)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w25))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w25 - 1))) - (16 * ((charge25 + mb) + da))) : Q) > ((((hiM + (3 * w25)) + charge25) + 8) : Q) ∧
    ((15 * ((loM + (da * (w25 - 1))) - (16 * ((charge25 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w25)) + charge25) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w25))) / ((3 * da) * wc25)) : Q) < ((pt25 + xi) : Q) ∧
    ((((ka * (height + (da * w25))) / ((3 * da) * wc25)) + (ra * (1 + ((w25 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w25) - charge25) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g26 : Q := ((3 * (((j - ra) * parent25) - ra)) / ka)
def parent26 : Q := (958680075253297 / 500000000000)
def debit26 : Q := parent26
def pt26 : Q := ((((ka * g26) / 3) + ra) / parent25)
theorem parentStep26 :
    (parent26 : Q) = ((min v ((down (grid * (min (g26 - xi) ((2 * g26) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent25 : Q) < (parent26 : Q) ∧
    (parent26 : Q) < (v : Q) := by decide +kernel

def area26 : Q := (((((2 * g26) - debit26) * b) - j) - (2 * xi))
theorem guards26 :
    (parent26 : Q) < (g26 : Q) ∧
    (parent26 : Q) < ((2 * parent25) : Q) ∧
    (g26 : Q) < ((2 * parent25) : Q) ∧
    (area26 : Q) > (xi : Q) ∧
    ((((2 * g26) - debit26) * b) : Q) > (ra : Q) ∧
    (((g26 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g26 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt26 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent25) * b) : Q) > ((2 * pt26) : Q) ∧
    (pt26 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw26 : Q := ((pad + pt26) + ra)
theorem raw26Price :
    (raw26 : Q) = (cap : Q) ∧
    ((cap - raw26) : Q) = (0 : Q) := by decide +kernel

def recognition26 : Q := (pad + pt26)
theorem recognition26Price :
    (recognition26 : Q) < (cap : Q) ∧
    ((cap - recognition26) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w26 : Q := 26475208247893140500811174647923486930865167090693171434788148262082392895246002035312
theorem wRounded26 :
    (w26 : Q) = ((up (g26 * eb)) : Q) := by decide +kernel

def wc26 : Q := 15456738231067951332943355815706803446219306549119181525654840156473003634828116619589
theorem wcRounded26 :
    (wc26 : Q) = ((up (parent25 * eb)) : Q) := by decide +kernel

def wp26 : Q := 26475208247755052867418414778531533311073339695399207443252372763973026555509316463469
theorem wpRounded26 :
    (wp26 : Q) = ((up (parent26 * eb)) : Q) := by decide +kernel

def charge26 : Q := wp26
theorem rounded26 :
    (w26 : Q) > (((max wc26 wp26) + 6) : Q) ∧
    (((max w26 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w26)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w26))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w26 - 1))) - (16 * ((charge26 + mb) + da))) : Q) > ((((hiM + (3 * w26)) + charge26) + 8) : Q) ∧
    ((15 * ((loM + (da * (w26 - 1))) - (16 * ((charge26 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w26)) + charge26) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w26))) / ((3 * da) * wc26)) : Q) < ((pt26 + xi) : Q) ∧
    ((((ka * (height + (da * w26))) / ((3 * da) * wc26)) + (ra * (1 + ((w26 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w26) - charge26) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g27 : Q := ((3 * (((j - ra) * parent26) - ra)) / ka)
def parent27 : Q := (821143526742209 / 250000000000)
def debit27 : Q := parent27
def pt27 : Q := ((((ka * g27) / 3) + ra) / parent26)
theorem parentStep27 :
    (parent27 : Q) = ((min v ((down (grid * (min (g27 - xi) ((2 * g27) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent26 : Q) < (parent27 : Q) ∧
    (parent27 : Q) < (v : Q) := by decide +kernel

def area27 : Q := (((((2 * g27) - debit27) * b) - j) - (2 * xi))
theorem guards27 :
    (parent27 : Q) < (g27 : Q) ∧
    (parent27 : Q) < ((2 * parent26) : Q) ∧
    (g27 : Q) < ((2 * parent26) : Q) ∧
    (area27 : Q) > (xi : Q) ∧
    ((((2 * g27) - debit27) * b) : Q) > (ra : Q) ∧
    (((g27 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g27 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt27 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent26) * b) : Q) > ((2 * pt27) : Q) ∧
    (pt27 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw27 : Q := ((pad + pt27) + ra)
theorem raw27Price :
    (raw27 : Q) = (cap : Q) ∧
    ((cap - raw27) : Q) = (0 : Q) := by decide +kernel

def recognition27 : Q := (pad + pt27)
theorem recognition27Price :
    (recognition27 : Q) < (cap : Q) ∧
    ((cap - recognition27) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w27 : Q := 45353911973435330482239257281449191692816446166889602931769987395597318368577807552567
theorem wRounded27 :
    (w27 : Q) = ((up (g27 * eb)) : Q) := by decide +kernel

def wc27 : Q := 26475208247755052867418414778531533311073339695399207443252372763973026555509316463469
theorem wcRounded27 :
    (wc27 : Q) = ((up (parent26 * eb)) : Q) := by decide +kernel

def wp27 : Q := 45353911973297241238014176951189912004789610838246964778719382308527556372039251342981
theorem wpRounded27 :
    (wp27 : Q) = ((up (parent27 * eb)) : Q) := by decide +kernel

def charge27 : Q := wp27
theorem rounded27 :
    (w27 : Q) > (((max wc27 wp27) + 6) : Q) ∧
    (((max w27 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w27)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w27))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w27 - 1))) - (16 * ((charge27 + mb) + da))) : Q) > ((((hiM + (3 * w27)) + charge27) + 8) : Q) ∧
    ((15 * ((loM + (da * (w27 - 1))) - (16 * ((charge27 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w27)) + charge27) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w27))) / ((3 * da) * wc27)) : Q) < ((pt27 + xi) : Q) ∧
    ((((ka * (height + (da * w27))) / ((3 * da) * wc27)) + (ra * (1 + ((w27 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w27) - charge27) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g28 : Q := ((3 * (((j - ra) * parent27) - ra)) / ka)
def parent28 : Q := (703389495488027 / 125000000000)
def debit28 : Q := parent28
def pt28 : Q := ((((ka * g28) / 3) + ra) / parent27)
theorem parentStep28 :
    (parent28 : Q) = ((min v ((down (grid * (min (g28 - xi) ((2 * g28) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent27 : Q) < (parent28 : Q) ∧
    (parent28 : Q) < (v : Q) := by decide +kernel

def area28 : Q := (((((2 * g28) - debit28) * b) - j) - (2 * xi))
theorem guards28 :
    (parent28 : Q) < (g28 : Q) ∧
    (parent28 : Q) < ((2 * parent27) : Q) ∧
    (g28 : Q) < ((2 * parent27) : Q) ∧
    (area28 : Q) > (xi : Q) ∧
    ((((2 * g28) - debit28) * b) : Q) > (ra : Q) ∧
    (((g28 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g28 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt28 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent27) * b) : Q) > ((2 * pt28) : Q) ∧
    (pt28 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw28 : Q := ((pad + pt28) + ra)
theorem raw28Price :
    (raw28 : Q) = (cap : Q) ∧
    ((cap - raw28) : Q) = (0 : Q) := by decide +kernel

def recognition28 : Q := (pad + pt28)
theorem recognition28Price :
    (recognition28 : Q) < (cap : Q) ∧
    ((cap - recognition28) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w28 : Q := 77700095592126172582920016279990548453452173663294665851751918760880154538264670247316
theorem wRounded28 :
    (w28 : Q) = ((up (g28 * eb)) : Q) := by decide +kernel

def wc28 : Q := 45353911973297241238014176951189912004789610838246964778719382308527556372039251342981
theorem wcRounded28 :
    (wc28 : Q) = ((up (parent27 * eb)) : Q) := by decide +kernel

def wp28 : Q := 77700095591988089237581970817935226830729023489416732616400394538404375960504649067304
theorem wpRounded28 :
    (wp28 : Q) = ((up (parent28 * eb)) : Q) := by decide +kernel

def charge28 : Q := wp28
theorem rounded28 :
    (w28 : Q) > (((max wc28 wp28) + 6) : Q) ∧
    (((max w28 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w28)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w28))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w28 - 1))) - (16 * ((charge28 + mb) + da))) : Q) > ((((hiM + (3 * w28)) + charge28) + 8) : Q) ∧
    ((15 * ((loM + (da * (w28 - 1))) - (16 * ((charge28 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w28)) + charge28) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w28))) / ((3 * da) * wc28)) : Q) < ((pt28 + xi) : Q) ∧
    ((((ka * (height + (da * w28))) / ((3 * da) * wc28)) + (ra * (1 + ((w28 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w28) - charge28) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g29 : Q := ((3 * (((j - ra) * parent28) - ra)) / ka)
def parent29 : Q := (4820377150801707 / 500000000000)
def debit29 : Q := parent29
def pt29 : Q := ((((ka * g29) / 3) + ra) / parent28)
theorem parentStep29 :
    (parent29 : Q) = ((min v ((down (grid * (min (g29 - xi) ((2 * g29) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent28 : Q) < (parent29 : Q) ∧
    (parent29 : Q) < (v : Q) := by decide +kernel

def area29 : Q := (((((2 * g29) - debit29) * b) - j) - (2 * xi))
theorem guards29 :
    (parent29 : Q) < (g29 : Q) ∧
    (parent29 : Q) < ((2 * parent28) : Q) ∧
    (g29 : Q) < ((2 * parent28) : Q) ∧
    (area29 : Q) > (xi : Q) ∧
    ((((2 * g29) - debit29) * b) : Q) > (ra : Q) ∧
    (((g29 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g29 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt29 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent28) * b) : Q) > ((2 * pt29) : Q) ∧
    (pt29 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw29 : Q := ((pad + pt29) + ra)
theorem raw29Price :
    (raw29 : Q) = (cap : Q) ∧
    ((cap - raw29) : Q) = (0 : Q) := by decide +kernel

def recognition29 : Q := (pad + pt29)
theorem recognition29Price :
    (recognition29 : Q) < (cap : Q) ∧
    ((cap - recognition29) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w29 : Q := 133121040266335544440653448797559234094551199080198397705699002022919911178320992480587
theorem wRounded29 :
    (w29 : Q) = ((up (g29 * eb)) : Q) := by decide +kernel

def wc29 : Q := 77700095591988089237581970817935226830729023489416732616400394538404375960504649067304
theorem wcRounded29 :
    (wc29 : Q) = ((up (parent28 * eb)) : Q) := by decide +kernel

def wp29 : Q := 133121040266197454120991979227637774177783952933621606466073178482830690463490934127351
theorem wpRounded29 :
    (wp29 : Q) = ((up (parent29 * eb)) : Q) := by decide +kernel

def charge29 : Q := wp29
theorem rounded29 :
    (w29 : Q) > (((max wc29 wp29) + 6) : Q) ∧
    (((max w29 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w29)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w29))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w29 - 1))) - (16 * ((charge29 + mb) + da))) : Q) > ((((hiM + (3 * w29)) + charge29) + 8) : Q) ∧
    ((15 * ((loM + (da * (w29 - 1))) - (16 * ((charge29 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w29)) + charge29) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w29))) / ((3 * da) * wc29)) : Q) < ((pt29 + xi) : Q) ∧
    ((((ka * (height + (da * w29))) / ((3 * da) * wc29)) + (ra * (1 + ((w29 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w29) - charge29) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g30 : Q := ((3 * (((j - ra) * parent29) - ra)) / ka)
def parent30 : Q := (516174917473043 / 31250000000)
def debit30 : Q := parent30
def pt30 : Q := ((((ka * g30) / 3) + ra) / parent29)
theorem parentStep30 :
    (parent30 : Q) = ((min v ((down (grid * (min (g30 - xi) ((2 * g30) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent29 : Q) < (parent30 : Q) ∧
    (parent30 : Q) < (v : Q) := by decide +kernel

def area30 : Q := (((((2 * g30) - debit30) * b) - j) - (2 * xi))
theorem guards30 :
    (parent30 : Q) < (g30 : Q) ∧
    (parent30 : Q) < ((2 * parent29) : Q) ∧
    (g30 : Q) < ((2 * parent29) : Q) ∧
    (area30 : Q) > (xi : Q) ∧
    ((((2 * g30) - debit30) * b) : Q) > (ra : Q) ∧
    (((g30 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g30 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt30 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent29) * b) : Q) > ((2 * pt30) : Q) ∧
    (pt30 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw30 : Q := ((pad + pt30) + ra)
theorem raw30Price :
    (raw30 : Q) = (cap : Q) ∧
    ((cap - raw30) : Q) = (0 : Q) := by decide +kernel

def recognition30 : Q := (pad + pt30)
theorem recognition30Price :
    (recognition30 : Q) < (cap : Q) ∧
    ((cap - recognition30) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w30 : Q := 228077562642810209159173119584987278926929646244302017663582524945323047577252680467068
theorem wRounded30 :
    (w30 : Q) = ((up (g30 * eb)) : Q) := by decide +kernel

def wc30 : Q := 133121040266197454120991979227637774177783952933621606466073178482830690463490934127351
theorem wcRounded30 :
    (wc30 : Q) = ((up (parent29 * eb)) : Q) := by decide +kernel

def wp30 : Q := 228077562642672119977364473382186710533879393859300625798755207795736255394307584022620
theorem wpRounded30 :
    (wp30 : Q) = ((up (parent30 * eb)) : Q) := by decide +kernel

def charge30 : Q := wp30
theorem rounded30 :
    (w30 : Q) > (((max wc30 wp30) + 6) : Q) ∧
    (((max w30 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w30)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w30))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w30 - 1))) - (16 * ((charge30 + mb) + da))) : Q) > ((((hiM + (3 * w30)) + charge30) + 8) : Q) ∧
    ((15 * ((loM + (da * (w30 - 1))) - (16 * ((charge30 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w30)) + charge30) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w30))) / ((3 * da) * wc30)) : Q) < ((pt30 + xi) : Q) ∧
    ((((ka * (height + (da * w30))) / ((3 * da) * wc30)) + (ra * (1 + ((w30 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w30) - charge30) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g31 : Q := ((3 * (((j - ra) * parent30) - ra)) / ka)
def parent31 : Q := (28300166305063483 / 1000000000000)
def debit31 : Q := parent31
def pt31 : Q := ((((ka * g31) / 3) + ra) / parent30)
theorem parentStep31 :
    (parent31 : Q) = ((min v ((down (grid * (min (g31 - xi) ((2 * g31) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent30 : Q) < (parent31 : Q) ∧
    (parent31 : Q) < (v : Q) := by decide +kernel

def area31 : Q := (((((2 * g31) - debit31) * b) - j) - (2 * xi))
theorem guards31 :
    (parent31 : Q) < (g31 : Q) ∧
    (parent31 : Q) < ((2 * parent30) : Q) ∧
    (g31 : Q) < ((2 * parent30) : Q) ∧
    (area31 : Q) > (xi : Q) ∧
    ((((2 * g31) - debit31) * b) : Q) > (ra : Q) ∧
    (((g31 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g31 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt31 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent30) * b) : Q) > ((2 * pt31) : Q) ∧
    (pt31 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw31 : Q := ((pad + pt31) + ra)
theorem raw31Price :
    (raw31 : Q) = (cap : Q) ∧
    ((cap - raw31) : Q) = (0 : Q) := by decide +kernel

def recognition31 : Q := (pad + pt31)
theorem recognition31Price :
    (recognition31 : Q) < (cap : Q) ∧
    ((cap - recognition31) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w31 : Q := 390773113843509164611350851272980348793015522328923008903123350148198145106626743206051
theorem wRounded31 :
    (w31 : Q) = ((up (g31 * eb)) : Q) := by decide +kernel

def wc31 : Q := 228077562642672119977364473382186710533879393859300625798755207795736255394307584022620
theorem wcRounded31 :
    (wc31 : Q) = ((up (parent30 * eb)) : Q) := by decide +kernel

def wp31 : Q := 390773113843371079691434996981600790417236562437220228928716330387118473156510723218904
theorem wpRounded31 :
    (wp31 : Q) = ((up (parent31 * eb)) : Q) := by decide +kernel

def charge31 : Q := wp31
theorem rounded31 :
    (w31 : Q) > (((max wc31 wp31) + 6) : Q) ∧
    (((max w31 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w31)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w31))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w31 - 1))) - (16 * ((charge31 + mb) + da))) : Q) > ((((hiM + (3 * w31)) + charge31) + 8) : Q) ∧
    ((15 * ((loM + (da * (w31 - 1))) - (16 * ((charge31 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w31)) + charge31) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w31))) / ((3 * da) * wc31)) : Q) < ((pt31 + xi) : Q) ∧
    ((((ka * (height + (da * w31))) / ((3 * da) * wc31)) + (ra * (1 + ((w31 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w31) - charge31) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g32 : Q := ((3 * (((j - ra) * parent31) - ra)) / ka)
def parent32 : Q := (24244026681852763 / 500000000000)
def debit32 : Q := parent32
def pt32 : Q := ((((ka * g32) / 3) + ra) / parent31)
theorem parentStep32 :
    (parent32 : Q) = ((min v ((down (grid * (min (g32 - xi) ((2 * g32) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent31 : Q) < (parent32 : Q) ∧
    (parent32 : Q) < (v : Q) := by decide +kernel

def area32 : Q := (((((2 * g32) - debit32) * b) - j) - (2 * xi))
theorem guards32 :
    (parent32 : Q) < (g32 : Q) ∧
    (parent32 : Q) < ((2 * parent31) : Q) ∧
    (g32 : Q) < ((2 * parent31) : Q) ∧
    (area32 : Q) > (xi : Q) ∧
    ((((2 * g32) - debit32) * b) : Q) > (ra : Q) ∧
    (((g32 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g32 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt32 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent31) * b) : Q) > ((2 * pt32) : Q) ∧
    (pt32 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw32 : Q := ((pad + pt32) + ra)
theorem raw32Price :
    (raw32 : Q) = (cap : Q) ∧
    ((cap - raw32) : Q) = (0 : Q) := by decide +kernel

def recognition32 : Q := (pad + pt32)
theorem recognition32Price :
    (recognition32 : Q) < (cap : Q) ∧
    ((cap - recognition32) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w32 : Q := 669530609569333252399289007788774235844093037517688967060427132118070231696171150452355
theorem wRounded32 :
    (w32 : Q) = ((up (g32 * eb)) : Q) := by decide +kernel

def wc32 : Q := 390773113843371079691434996981600790417236562437220228928716330387118473156510723218904
theorem wcRounded32 :
    (wc32 : Q) = ((up (parent31 * eb)) : Q) := by decide +kernel

def wp32 : Q := 669530609569195170004122091150467913827401842158079928975280790386300973417992908911870
theorem wpRounded32 :
    (wp32 : Q) = ((up (parent32 * eb)) : Q) := by decide +kernel

def charge32 : Q := wp32
theorem rounded32 :
    (w32 : Q) > (((max wc32 wp32) + 6) : Q) ∧
    (((max w32 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w32)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w32))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w32 - 1))) - (16 * ((charge32 + mb) + da))) : Q) > ((((hiM + (3 * w32)) + charge32) + 8) : Q) ∧
    ((15 * ((loM + (da * (w32 - 1))) - (16 * ((charge32 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w32)) + charge32) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w32))) / ((3 * da) * wc32)) : Q) < ((pt32 + xi) : Q) ∧
    ((((ka * (height + (da * w32))) / ((3 * da) * wc32)) + (ra * (1 + ((w32 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w32) - charge32) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g33 : Q := ((3 * (((j - ra) * parent32) - ra)) / ka)
def parent33 : Q := (20769337743670487 / 250000000000)
def debit33 : Q := parent33
def pt33 : Q := ((((ka * g33) / 3) + ra) / parent32)
theorem parentStep33 :
    (parent33 : Q) = ((min v ((down (grid * (min (g33 - xi) ((2 * g33) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent32 : Q) < (parent33 : Q) ∧
    (parent33 : Q) < (v : Q) := by decide +kernel

def area33 : Q := (((((2 * g33) - debit33) * b) - j) - (2 * xi))
theorem guards33 :
    (parent33 : Q) < (g33 : Q) ∧
    (parent33 : Q) < ((2 * parent32) : Q) ∧
    (g33 : Q) < ((2 * parent32) : Q) ∧
    (area33 : Q) > (xi : Q) ∧
    ((((2 * g33) - debit33) * b) : Q) > (ra : Q) ∧
    (((g33 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g33 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt33 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent32) * b) : Q) > ((2 * pt33) : Q) ∧
    (pt33 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw33 : Q := ((pad + pt33) + ra)
theorem raw33Price :
    (raw33 : Q) = (cap : Q) ∧
    ((cap - raw33) : Q) = (0 : Q) := by decide +kernel

def recognition33 : Q := (pad + pt33)
theorem recognition33Price :
    (recognition33 : Q) < (cap : Q) ∧
    ((cap - recognition33) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w33 : Q := 1147145030184166892894038185335601167332714355270384625234583285326349294499867885641561
theorem wRounded33 :
    (w33 : Q) = ((up (g33 * eb)) : Q) := by decide +kernel

def wc33 : Q := 669530609569195170004122091150467913827401842158079928975280790386300973417992908911870
theorem wcRounded33 :
    (wc33 : Q) = ((up (parent32 * eb)) : Q) := by decide +kernel

def wp33 : Q := 1147145030184028806764100582420965699052854252374779148578611999886063810939449766094711
theorem wpRounded33 :
    (wp33 : Q) = ((up (parent33 * eb)) : Q) := by decide +kernel

def charge33 : Q := wp33
theorem rounded33 :
    (w33 : Q) > (((max wc33 wp33) + 6) : Q) ∧
    (((max w33 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w33)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w33))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w33 - 1))) - (16 * ((charge33 + mb) + da))) : Q) > ((((hiM + (3 * w33)) + charge33) + 8) : Q) ∧
    ((15 * ((loM + (da * (w33 - 1))) - (16 * ((charge33 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w33)) + charge33) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w33))) / ((3 * da) * wc33)) : Q) < ((pt33 + xi) : Q) ∧
    ((((ka * (height + (da * w33))) / ((3 * da) * wc33)) + (ra * (1 + ((w33 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w33) - charge33) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g34 : Q := ((3 * (((j - ra) * parent33) - ra)) / ka)
def parent34 : Q := (71170788688324413 / 500000000000)
def debit34 : Q := parent34
def pt34 : Q := ((((ka * g34) / 3) + ra) / parent33)
theorem parentStep34 :
    (parent34 : Q) = ((min v ((down (grid * (min (g34 - xi) ((2 * g34) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent33 : Q) < (parent34 : Q) ∧
    (parent34 : Q) < (v : Q) := by decide +kernel

def area34 : Q := (((((2 * g34) - debit34) * b) - j) - (2 * xi))
theorem guards34 :
    (parent34 : Q) < (g34 : Q) ∧
    (parent34 : Q) < ((2 * parent33) : Q) ∧
    (g34 : Q) < ((2 * parent33) : Q) ∧
    (area34 : Q) > (xi : Q) ∧
    ((((2 * g34) - debit34) * b) : Q) > (ra : Q) ∧
    (((g34 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g34 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt34 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent33) * b) : Q) > ((2 * pt34) : Q) ∧
    (pt34 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw34 : Q := ((pad + pt34) + ra)
theorem raw34Price :
    (raw34 : Q) = (cap : Q) ∧
    ((cap - raw34) : Q) = (0 : Q) := by decide +kernel

def recognition34 : Q := (pad + pt34)
theorem recognition34Price :
    (recognition34 : Q) < (cap : Q) ∧
    ((cap - recognition34) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w34 : Q := 1965474719168062453135086408273665471499568354042946495326332787777936152038862418485396
theorem wRounded34 :
    (w34 : Q) = ((up (g34 * eb)) : Q) := by decide +kernel

def wc34 : Q := 1147145030184028806764100582420965699052854252374779148578611999886063810939449766094711
theorem wcRounded34 :
    (wc34 : Q) = ((up (parent33 * eb)) : Q) := by decide +kernel

def wp34 : Q := 1965474719167924367055929163695736762907002469425151565394756222991098503121042301996036
theorem wpRounded34 :
    (wp34 : Q) = ((up (parent34 * eb)) : Q) := by decide +kernel

def charge34 : Q := wp34
theorem rounded34 :
    (w34 : Q) > (((max wc34 wp34) + 6) : Q) ∧
    (((max w34 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w34)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w34))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w34 - 1))) - (16 * ((charge34 + mb) + da))) : Q) > ((((hiM + (3 * w34)) + charge34) + 8) : Q) ∧
    ((15 * ((loM + (da * (w34 - 1))) - (16 * ((charge34 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w34)) + charge34) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w34))) / ((3 * da) * wc34)) : Q) < ((pt34 + xi) : Q) ∧
    ((((ka * (height + (da * w34))) / ((3 * da) * wc34)) + (ra * (1 + ((w34 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w34) - charge34) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g35 : Q := ((3 * (((j - ra) * parent34) - ra)) / ka)
def parent35 : Q := (60970764773807949 / 250000000000)
def debit35 : Q := parent35
def pt35 : Q := ((((ka * g35) / 3) + ra) / parent34)
theorem parentStep35 :
    (parent35 : Q) = ((min v ((down (grid * (min (g35 - xi) ((2 * g35) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent34 : Q) < (parent35 : Q) ∧
    (parent35 : Q) < (v : Q) := by decide +kernel

def area35 : Q := (((((2 * g35) - debit35) * b) - j) - (2 * xi))
theorem guards35 :
    (parent35 : Q) < (g35 : Q) ∧
    (parent35 : Q) < ((2 * parent34) : Q) ∧
    (g35 : Q) < ((2 * parent34) : Q) ∧
    (area35 : Q) > (xi : Q) ∧
    ((((2 * g35) - debit35) * b) : Q) > (ra : Q) ∧
    (((g35 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g35 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt35 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent34) * b) : Q) > ((2 * pt35) : Q) ∧
    (pt35 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw35 : Q := ((pad + pt35) + ra)
theorem raw35Price :
    (raw35 : Q) = (cap : Q) ∧
    ((cap - raw35) : Q) = (0 : Q) := by decide +kernel

def recognition35 : Q := (pad + pt35)
theorem recognition35Price :
    (recognition35 : Q) < (cap : Q) ∧
    ((cap - recognition35) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w35 : Q := 3367575348814924056379088768600640416217553544491053362822069970731579712616631795320549
theorem wRounded35 :
    (w35 : Q) = ((up (g35 * eb)) : Q) := by decide +kernel

def wc35 : Q := 1965474719167924367055929163695736762907002469425151565394756222991098503121042301996036
theorem wcRounded35 :
    (wc35 : Q) = ((up (parent34 * eb)) : Q) := by decide +kernel

def wp35 : Q := 3367575348814785965309111801686542411259497884014035492128440629364390929491392922718157
theorem wpRounded35 :
    (wp35 : Q) = ((up (parent35 * eb)) : Q) := by decide +kernel

def charge35 : Q := wp35
theorem rounded35 :
    (w35 : Q) > (((max wc35 wp35) + 6) : Q) ∧
    (((max w35 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w35)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w35))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w35 - 1))) - (16 * ((charge35 + mb) + da))) : Q) > ((((hiM + (3 * w35)) + charge35) + 8) : Q) ∧
    ((15 * ((loM + (da * (w35 - 1))) - (16 * ((charge35 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w35)) + charge35) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w35))) / ((3 * da) * wc35)) : Q) < ((pt35 + xi) : Q) ∧
    ((((ka * (height + (da * w35))) / ((3 * da) * wc35)) + (ra * (1 + ((w35 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w35) - charge35) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g36 : Q := ((3 * (((j - ra) * parent35) - ra)) / ka)
def parent36 : Q := (208930537382392309 / 500000000000)
def debit36 : Q := parent36
def pt36 : Q := ((((ka * g36) / 3) + ra) / parent35)
theorem parentStep36 :
    (parent36 : Q) = ((min v ((down (grid * (min (g36 - xi) ((2 * g36) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent35 : Q) < (parent36 : Q) ∧
    (parent36 : Q) < (v : Q) := by decide +kernel

def area36 : Q := (((((2 * g36) - debit36) * b) - j) - (2 * xi))
theorem guards36 :
    (parent36 : Q) < (g36 : Q) ∧
    (parent36 : Q) < ((2 * parent35) : Q) ∧
    (g36 : Q) < ((2 * parent35) : Q) ∧
    (area36 : Q) > (xi : Q) ∧
    ((((2 * g36) - debit36) * b) : Q) > (ra : Q) ∧
    (((g36 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g36 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt36 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent35) * b) : Q) > ((2 * pt36) : Q) ∧
    (pt36 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw36 : Q := ((pad + pt36) + ra)
theorem raw36Price :
    (raw36 : Q) = (cap : Q) ∧
    ((cap - raw36) : Q) = (0 : Q) := by decide +kernel

def recognition36 : Q := (pad + pt36)
theorem recognition36Price :
    (recognition36 : Q) < (cap : Q) ∧
    ((cap - recognition36) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w36 : Q := 5769890946208352736794164158111775387437801993313793681448427753306887831559129683038992
theorem wRounded36 :
    (w36 : Q) = ((up (g36 * eb)) : Q) := by decide +kernel

def wc36 : Q := 3367575348814785965309111801686542411259497884014035492128440629364390929491392922718157
theorem wcRounded36 :
    (wc36 : Q) = ((up (parent35 * eb)) : Q) := by decide +kernel

def wp36 : Q := 5769890946208214649883399099105102899726284925534677125917129097663669429711747122685559
theorem wpRounded36 :
    (wp36 : Q) = ((up (parent36 * eb)) : Q) := by decide +kernel

def charge36 : Q := wp36
theorem rounded36 :
    (w36 : Q) > (((max wc36 wp36) + 6) : Q) ∧
    (((max w36 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w36)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w36))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w36 - 1))) - (16 * ((charge36 + mb) + da))) : Q) > ((((hiM + (3 * w36)) + charge36) + 8) : Q) ∧
    ((15 * ((loM + (da * (w36 - 1))) - (16 * ((charge36 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w36)) + charge36) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w36))) / ((3 * da) * wc36)) : Q) < ((pt36 + xi) : Q) ∧
    ((((ka * (height + (da * w36))) / ((3 * da) * wc36)) + (ra * (1 + ((w36 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w36) - charge36) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g37 : Q := ((3 * (((j - ra) * parent36) - ra)) / ka)
def parent37 : Q := (44746849631076997 / 62500000000)
def debit37 : Q := parent37
def pt37 : Q := ((((ka * g37) / 3) + ra) / parent36)
theorem parentStep37 :
    (parent37 : Q) = ((min v ((down (grid * (min (g37 - xi) ((2 * g37) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent36 : Q) < (parent37 : Q) ∧
    (parent37 : Q) < (v : Q) := by decide +kernel

def area37 : Q := (((((2 * g37) - debit37) * b) - j) - (2 * xi))
theorem guards37 :
    (parent37 : Q) < (g37 : Q) ∧
    (parent37 : Q) < ((2 * parent36) : Q) ∧
    (g37 : Q) < ((2 * parent36) : Q) ∧
    (area37 : Q) > (xi : Q) ∧
    ((((2 * g37) - debit37) * b) : Q) > (ra : Q) ∧
    (((g37 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g37 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt37 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent36) * b) : Q) > ((2 * pt37) : Q) ∧
    (pt37 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw37 : Q := ((pad + pt37) + ra)
theorem raw37Price :
    (raw37 : Q) = (cap : Q) ∧
    ((cap - raw37) : Q) = (0 : Q) := by decide +kernel

def recognition37 : Q := (pad + pt37)
theorem recognition37Price :
    (recognition37 : Q) < (cap : Q) ∧
    ((cap - recognition37) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w37 : Q := 9885943751158081943269526632737684598242744789901955464247739603774050980253697938754252
theorem wRounded37 :
    (w37 : Q) = ((up (g37 * eb)) : Q) := by decide +kernel

def wc37 : Q := 5769890946208214649883399099105102899726284925534677125917129097663669429711747122685559
theorem wcRounded37 :
    (wc37 : Q) = ((up (parent36 * eb)) : Q) := by decide +kernel

def wp37 : Q := 9885943751157943853552169574625368669748840832355405946052863443015022148442009761342911
theorem wpRounded37 :
    (wp37 : Q) = ((up (parent37 * eb)) : Q) := by decide +kernel

def charge37 : Q := wp37
theorem rounded37 :
    (w37 : Q) > (((max wc37 wp37) + 6) : Q) ∧
    (((max w37 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w37)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w37))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w37 - 1))) - (16 * ((charge37 + mb) + da))) : Q) > ((((hiM + (3 * w37)) + charge37) + 8) : Q) ∧
    ((15 * ((loM + (da * (w37 - 1))) - (16 * ((charge37 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w37)) + charge37) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w37))) / ((3 * da) * wc37)) : Q) < ((pt37 + xi) : Q) ∧
    ((((ka * (height + (da * w37))) / ((3 * da) * wc37)) + (ra * (1 + ((w37 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w37) - charge37) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g38 : Q := ((3 * (((j - ra) * parent37) - ra)) / ka)
def parent38 : Q := 1048576
def debit38 : Q := parent38
def pt38 : Q := ((((ka * g38) / 3) + ra) / parent37)
theorem parentStep38 :
    (parent38 : Q) = ((min v ((down (grid * (min (g38 - xi) ((2 * g38) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent37 : Q) < (parent38 : Q) ∧
    (parent38 : Q) = (v : Q) := by decide +kernel

def area38 : Q := (((((2 * g38) - debit38) * b) - j) - (2 * xi))
theorem guards38 :
    (parent38 : Q) < (g38 : Q) ∧
    (parent38 : Q) < ((2 * parent37) : Q) ∧
    (g38 : Q) < ((2 * parent37) : Q) ∧
    (area38 : Q) > (xi : Q) ∧
    ((((2 * g38) - debit38) * b) : Q) > (ra : Q) ∧
    (((g38 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g38 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt38 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent37) * b) : Q) > ((2 * pt38) : Q) ∧
    (pt38 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw38 : Q := ((pad + pt38) + ra)
theorem raw38Price :
    (raw38 : Q) = (cap : Q) ∧
    ((cap - raw38) : Q) = (0 : Q) := by decide +kernel

def recognition38 : Q := (pad + pt38)
theorem recognition38Price :
    (recognition38 : Q) < (cap : Q) ∧
    ((cap - recognition38) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w38 : Q := 16938260570612153781682599629138299472589384673791092175225626116608342764673794899782566
theorem wRounded38 :
    (w38 : Q) = ((up (g38 * eb)) : Q) := by decide +kernel

def wc38 : Q := 9885943751157943853552169574625368669748840832355405946052863443015022148442009761342911
theorem wcRounded38 :
    (wc38 : Q) = ((up (parent37 * eb)) : Q) := by decide +kernel

def wp38 : Q := 14478901085048147005259940711102620271205551774282893095736203800008252943824015601958912
theorem wpRounded38 :
    (wp38 : Q) = ((up (parent38 * eb)) : Q) := by decide +kernel

def charge38 : Q := wp38
theorem rounded38 :
    (w38 : Q) > (((max wc38 wp38) + 6) : Q) ∧
    (((max w38 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w38)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w38))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w38 - 1))) - (16 * ((charge38 + mb) + da))) : Q) > ((((hiM + (3 * w38)) + charge38) + 8) : Q) ∧
    ((15 * ((loM + (da * (w38 - 1))) - (16 * ((charge38 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w38)) + charge38) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w38))) / ((3 * da) * wc38)) : Q) < ((pt38 + xi) : Q) ∧
    ((((ka * (height + (da * w38))) / ((3 * da) * wc38)) + (ra * (1 + ((w38 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w38) - charge38) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g39 : Q := ((3 * (((j - ra) * parent38) - ra)) / ka)
def parent39 : Q := v
def debit39 : Q := (2 * v)
def pt39 : Q := ((((ka * g39) / 3) + ra) / parent38)
theorem entryCutoff :
    (parent38 : Q) = (v : Q) ∧
    (parent39 : Q) = (v : Q) ∧
    (debit39 : Q) = ((2 * v) : Q) := by decide +kernel

def area39 : Q := (((((2 * g39) - debit39) * b) - j) - (2 * xi))
theorem guards39 :
    (parent39 : Q) < (g39 : Q) ∧
    (parent39 : Q) < ((2 * parent38) : Q) ∧
    (g39 : Q) < ((2 * parent38) : Q) ∧
    (area39 : Q) > (xi : Q) ∧
    ((((2 * g39) - debit39) * b) : Q) > (ra : Q) ∧
    (((g39 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g39 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt39 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent38) * b) : Q) > ((2 * pt39) : Q) ∧
    (pt39 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw39 : Q := ((pad + pt39) + ra)
theorem raw39Price :
    (raw39 : Q) = (cap : Q) ∧
    ((cap - raw39) : Q) = (0 : Q) := by decide +kernel

def recognition39 : Q := (pad + pt39)
theorem recognition39Price :
    (recognition39 : Q) < (cap : Q) ∧
    ((cap - recognition39) : Q) = ((13657021 / 50000000) : Q) := by decide +kernel

def w39 : Q := 24807690772741062934343944707245090348406105647739600288188460645652510463952925082275038
theorem wRounded39 :
    (w39 : Q) = ((up (g39 * eb)) : Q) := by decide +kernel

def wc39 : Q := 14478901085048147005259940711102620271205551774282893095736203800008252943824015601958912
theorem wcRounded39 :
    (wc39 : Q) = ((up (parent38 * eb)) : Q) := by decide +kernel

def wp39 : Q := 14478901085048147005259940711102620271205551774282893095736203800008252943824015601958912
theorem wpRounded39 :
    (wp39 : Q) = ((up (parent39 * eb)) : Q) := by decide +kernel

def charge39 : Q := (wp39 + wc39)
theorem rounded39 :
    (w39 : Q) > (((max wc39 wp39) + 6) : Q) ∧
    (((max w39 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w39)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w39))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w39 - 1))) - (16 * ((charge39 + mb) + da))) : Q) > ((((hiM + (3 * w39)) + charge39) + 8) : Q) ∧
    ((15 * ((loM + (da * (w39 - 1))) - (16 * ((charge39 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w39)) + charge39) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w39))) / ((3 * da) * wc39)) : Q) < ((pt39 + xi) : Q) ∧
    ((((ka * (height + (da * w39))) / ((3 * da) * wc39)) + (ra * (1 + ((w39 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w39) - charge39) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

theorem leastArea :
    (area10 : Q) ≤ (area01 : Q) ∧
    (area10 : Q) ≤ (area02 : Q) ∧
    (area10 : Q) ≤ (area03 : Q) ∧
    (area10 : Q) ≤ (area04 : Q) ∧
    (area10 : Q) ≤ (area05 : Q) ∧
    (area10 : Q) ≤ (area06 : Q) ∧
    (area10 : Q) ≤ (area07 : Q) ∧
    (area10 : Q) ≤ (area08 : Q) ∧
    (area10 : Q) ≤ (area09 : Q) ∧
    (area10 : Q) ≤ (area10 : Q) ∧
    (area10 : Q) ≤ (area11 : Q) ∧
    (area10 : Q) ≤ (area12 : Q) ∧
    (area10 : Q) ≤ (area13 : Q) ∧
    (area10 : Q) ≤ (area14 : Q) ∧
    (area10 : Q) ≤ (area15 : Q) ∧
    (area10 : Q) ≤ (area16 : Q) ∧
    (area10 : Q) ≤ (area17 : Q) ∧
    (area10 : Q) ≤ (area18 : Q) ∧
    (area10 : Q) ≤ (area19 : Q) ∧
    (area10 : Q) ≤ (area20 : Q) ∧
    (area10 : Q) ≤ (area21 : Q) ∧
    (area10 : Q) ≤ (area22 : Q) ∧
    (area10 : Q) ≤ (area23 : Q) ∧
    (area10 : Q) ≤ (area24 : Q) ∧
    (area10 : Q) ≤ (area25 : Q) ∧
    (area10 : Q) ≤ (area26 : Q) ∧
    (area10 : Q) ≤ (area27 : Q) ∧
    (area10 : Q) ≤ (area28 : Q) ∧
    (area10 : Q) ≤ (area29 : Q) ∧
    (area10 : Q) ≤ (area30 : Q) ∧
    (area10 : Q) ≤ (area31 : Q) ∧
    (area10 : Q) ≤ (area32 : Q) ∧
    (area10 : Q) ≤ (area33 : Q) ∧
    (area10 : Q) ≤ (area34 : Q) ∧
    (area10 : Q) ≤ (area35 : Q) ∧
    (area10 : Q) ≤ (area36 : Q) ∧
    (area10 : Q) ≤ (area37 : Q) ∧
    (area10 : Q) ≤ (area38 : Q) ∧
    (area10 : Q) ≤ (area39 : Q) ∧
    (area10 : Q) = ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) := by decide +kernel

theorem allFirstBands (i : Q) : offset + (total-(i-1)*unit) + i*unit = harvestOne := by
  unfold harvestOne draws
  ring
theorem allSecondBands (i : Q) : offset + tailTwo + (last-i+1)*unit + i*unit = harvestTwo := by
  unfold harvestTwo
  ring
def charges : List Q := [
  nearRaw,
  farRaw,
  topRaw,
  nearTest,
  trialDivision,
  assembly,
  dependence,
  products,
  shortProbes,
  retainedSigns,
  expandedSigns,
  admissions,
  splitBatch,
  farLedgerTest,
  topLedgerTest,
  draws,
  harvestOne,
  timerOne,
  harvestTwo,
  timerTwo,
  raw01,
  recognition01,
  raw02,
  recognition02,
  raw03,
  recognition03,
  raw04,
  recognition04,
  raw05,
  recognition05,
  raw06,
  recognition06,
  raw07,
  recognition07,
  raw08,
  recognition08,
  raw09,
  recognition09,
  raw10,
  recognition10,
  raw11,
  recognition11,
  raw12,
  recognition12,
  raw13,
  recognition13,
  raw14,
  recognition14,
  raw15,
  recognition15,
  raw16,
  recognition16,
  raw17,
  recognition17,
  raw18,
  recognition18,
  raw19,
  recognition19,
  raw20,
  recognition20,
  raw21,
  recognition21,
  raw22,
  recognition22,
  raw23,
  recognition23,
  raw24,
  recognition24,
  raw25,
  recognition25,
  raw26,
  recognition26,
  raw27,
  recognition27,
  raw28,
  recognition28,
  raw29,
  recognition29,
  raw30,
  recognition30,
  raw31,
  recognition31,
  raw32,
  recognition32,
  raw33,
  recognition33,
  raw34,
  recognition34,
  raw35,
  recognition35,
  raw36,
  recognition36,
  raw37,
  recognition37,
  raw38,
  recognition38,
  raw39,
  recognition39]
theorem roundMaximum :
    charges.max? = some cap ∧
    charges.count cap = 39 ∧
    (charges.filter (fun price => decide (price < cap))).max? = some timerTwo := by decide +kernel

def oldLo : Q := ((down ((n - 1) / dOld)) - 1)
def oldHi : Q := (n / dOld)
def oldScale : Q := ((dOld * mb) / k)
def pr : Q := ((z * oldHi) / (m ^ 2))
def ch : Q := ((x * oldHi) / (m ^ 2))
def wl : Q := ((h * oldLo) / (m ^ 2))
def wu : Q := ((h * oldHi) / (m ^ 2))
def sqrtOld : Q := 4513301204821090413374208436964117168780
def splitAt : Q := (sqrtOld * eb)
def emax : Q := ((down (x * oldHi)) - eb)
theorem roundedTopGuards :
    ((sqrtOld ^ 2) : Q) ≤ (dOld : Q) ∧
    (dOld : Q) < (((sqrtOld + 1) ^ 2) : Q) ∧
    ((trim * pr) : Q) > (4 : Q) ∧
    (((trim * pr) - wu) : Q) > (4 : Q) ∧
    (((trim * pr) - ch) : Q) > (4 : Q) ∧
    (((1 - trim) * pr) : Q) > (4 : Q) ∧
    (((2 * wl) - pr) : Q) > (4 : Q) ∧
    (ch : Q) > ((eb + 2) : Q) ∧
    ((wl - ch) : Q) > (7 : Q) ∧
    ((oldLo - (z * oldHi)) : Q) > (4 : Q) ∧
    (((255 * oldLo) / 512) : Q) > (2 : Q) ∧
    ((((255 * (oldLo + ((wl - pr) * (m ^ 2)))) - ((513 * ch) * (m ^ 2))) / 512) : Q) > (2 : Q) ∧
    (emax : Q) > ((splitAt + 1) : Q) ∧
    ((((width * eb) + (slope * emax)) + 1) : Q) < ((h * oldLo) : Q) ∧
    (((width - 1) * eb) : Q) > (6 : Q) := by decide +kernel

def ptNearStart : Q := ((k * ((((1 + (2 * h)) * oldHi) + (32 * (mb + dOld))) + (dOld * (((width * eb) + (slope * 1)) + 1)))) / ((3 * dOld) * ((eb + (shrink * 1)) - 1)))
def ptNearEnd : Q := ((k * ((((1 + (2 * h)) * oldHi) + (32 * (mb + dOld))) + (dOld * (((width * eb) + (slope * splitAt)) + 1)))) / ((3 * dOld) * ((eb + (shrink * splitAt)) - 1)))
theorem roundedNear :
    (((max ptNearStart ptNearEnd) + (((1 + ((((width * eb) + (slope * splitAt)) + 1) / oldLo)) * rho) / v)) : Q) < ((nearJoint + xi) : Q) ∧
    ((((((2 * width) - 1) * eb) + (((2 * slope) - 1) * 1)) - (up ((nearJoint + xi) * oldScale))) : Q) > ((xi * oldScale) : Q) := by decide +kernel

def ptFarStart : Q := ((k * ((((1 + (2 * h)) * oldHi) + (32 * (mb + dOld))) + (dOld * (((width * eb) + (slope * (splitAt + 1))) + 1)))) / ((3 * dOld) * ((eb + (shrink * (splitAt + 1))) - 1)))
def ptFarEnd : Q := ((k * ((((1 + (2 * h)) * oldHi) + (32 * (mb + dOld))) + (dOld * (((width * eb) + (slope * emax)) + 1)))) / ((3 * dOld) * ((eb + (shrink * emax)) - 1)))
theorem roundedFar :
    (((max ptFarStart ptFarEnd) + (((1 + ((((width * eb) + (slope * emax)) + 1) / oldLo)) * rho) / 1)) : Q) < ((farJoint + xi) : Q) ∧
    ((((((2 * width) - 1) * eb) + (((2 * slope) - 1) * (splitAt + 1))) - (up ((farJoint + xi) * oldScale))) : Q) > ((xi * oldScale) : Q) := by decide +kernel

theorem breakpoint1 :
    (((eb + (down (shrink * 1))) + 6) : Q) ≤ ((up ((width * eb) + (slope * 1))) : Q) ∧
    ((up ((width * eb) + (slope * 1))) : Q) ≤ ((up (h * oldHi)) : Q) ∧
    ((eb + (down (shrink * 1))) : Q) < ((eb + 1) : Q) ∧
    ((((k * ((((oldHi + (2 * (up (h * oldHi)))) + (dOld * (up ((width * eb) + (slope * 1))))) + dOld) + (32 * mb))) / ((3 * dOld) * (eb + (down (shrink * 1))))) + ((rho * (1 + ((up ((width * eb) + (slope * 1))) / (oldHi - 2)))) / v)) : Q) < ((nearJoint + xi) : Q) ∧
    (((((2 * (up ((width * eb) + (slope * 1)))) - eb) - 1) - (up ((nearJoint + xi) * oldScale))) : Q) > ((xi * oldScale) : Q) := by decide +kernel

theorem breakpoint2 :
    (((eb + (down (shrink * 2))) + 6) : Q) ≤ ((up ((width * eb) + (slope * 2))) : Q) ∧
    ((up ((width * eb) + (slope * 2))) : Q) ≤ ((up (h * oldHi)) : Q) ∧
    ((eb + (down (shrink * 2))) : Q) < ((eb + 2) : Q) ∧
    ((((k * ((((oldHi + (2 * (up (h * oldHi)))) + (dOld * (up ((width * eb) + (slope * 2))))) + dOld) + (32 * mb))) / ((3 * dOld) * (eb + (down (shrink * 2))))) + ((rho * (1 + ((up ((width * eb) + (slope * 2))) / (oldHi - 2)))) / v)) : Q) < ((nearJoint + xi) : Q) ∧
    (((((2 * (up ((width * eb) + (slope * 2)))) - eb) - 2) - (up ((nearJoint + xi) * oldScale))) : Q) > ((xi * oldScale) : Q) := by decide +kernel

theorem breakpoint3 :
    (((eb + (down (shrink * (splitAt - 1)))) + 6) : Q) ≤ ((up ((width * eb) + (slope * (splitAt - 1)))) : Q) ∧
    ((up ((width * eb) + (slope * (splitAt - 1)))) : Q) ≤ ((up (h * oldHi)) : Q) ∧
    ((eb + (down (shrink * (splitAt - 1)))) : Q) < ((eb + (splitAt - 1)) : Q) ∧
    ((((k * ((((oldHi + (2 * (up (h * oldHi)))) + (dOld * (up ((width * eb) + (slope * (splitAt - 1)))))) + dOld) + (32 * mb))) / ((3 * dOld) * (eb + (down (shrink * (splitAt - 1)))))) + ((rho * (1 + ((up ((width * eb) + (slope * (splitAt - 1)))) / (oldHi - 2)))) / v)) : Q) < ((nearJoint + xi) : Q) ∧
    (((((2 * (up ((width * eb) + (slope * (splitAt - 1))))) - eb) - (splitAt - 1)) - (up ((nearJoint + xi) * oldScale))) : Q) > ((xi * oldScale) : Q) := by decide +kernel

theorem breakpoint4 :
    (((eb + (down (shrink * splitAt))) + 6) : Q) ≤ ((up ((width * eb) + (slope * splitAt))) : Q) ∧
    ((up ((width * eb) + (slope * splitAt))) : Q) ≤ ((up (h * oldHi)) : Q) ∧
    ((eb + (down (shrink * splitAt))) : Q) < ((eb + splitAt) : Q) ∧
    ((((k * ((((oldHi + (2 * (up (h * oldHi)))) + (dOld * (up ((width * eb) + (slope * splitAt))))) + dOld) + (32 * mb))) / ((3 * dOld) * (eb + (down (shrink * splitAt))))) + ((rho * (1 + ((up ((width * eb) + (slope * splitAt))) / (oldHi - 2)))) / v)) : Q) < ((nearJoint + xi) : Q) ∧
    (((((2 * (up ((width * eb) + (slope * splitAt)))) - eb) - splitAt) - (up ((nearJoint + xi) * oldScale))) : Q) > ((xi * oldScale) : Q) := by decide +kernel

theorem breakpoint5 :
    (((eb + (down (shrink * (splitAt + 1)))) + 6) : Q) ≤ ((up ((width * eb) + (slope * (splitAt + 1)))) : Q) ∧
    ((up ((width * eb) + (slope * (splitAt + 1)))) : Q) ≤ ((up (h * oldHi)) : Q) ∧
    ((eb + (down (shrink * (splitAt + 1)))) : Q) < ((eb + (splitAt + 1)) : Q) ∧
    ((((k * ((((oldHi + (2 * (up (h * oldHi)))) + (dOld * (up ((width * eb) + (slope * (splitAt + 1)))))) + dOld) + (32 * mb))) / ((3 * dOld) * (eb + (down (shrink * (splitAt + 1)))))) + (rho * (1 + ((up ((width * eb) + (slope * (splitAt + 1)))) / (oldHi - 2))))) : Q) < ((farJoint + xi) : Q) ∧
    (((((2 * (up ((width * eb) + (slope * (splitAt + 1))))) - eb) - (splitAt + 1)) - (up ((farJoint + xi) * oldScale))) : Q) > ((xi * oldScale) : Q) := by decide +kernel

def i1 : Q := 1
def e1 : Q := ((down (ch * (i1 ^ 2))) - eb)
theorem sampleTop1 :
    ((max (down (pr * ((i1 - 1) ^ 2))) (max (up (wu * (i1 ^ 2))) (down (ch * (i1 ^ 2))))) : Q) < ((up (trim * (down (pr * (i1 ^ 2))))) : Q) ∧
    ((up (trim * (down (pr * (i1 ^ 2))))) : Q) < ((down (pr * (i1 ^ 2))) : Q) ∧
    ((down (pr * (i1 ^ 2))) : Q) < ((min (2 * (up (wl * (i1 ^ 2)))) oldLo) : Q) ∧
    (eb : Q) < ((down (ch * (i1 ^ 2))) : Q) ∧
    (((down (ch * (i1 ^ 2))) + 6) : Q) ≤ ((up (wl * (i1 ^ 2))) : Q) ∧
    ((513 * (down (ch * (i1 ^ 2)))) : Q) < ((255 * ((oldLo + (up (wl * (i1 ^ 2)))) - (down (pr * (i1 ^ 2))))) : Q) := by decide +kernel

theorem sampleDepth1 :
    afterShrink 304 e1.floor.toNat = 0 ∧
    0 < afterShrink 303 e1.floor.toNat := by decide +kernel

def i2 : Q := 2
def e2 : Q := ((down (ch * (i2 ^ 2))) - eb)
theorem sampleTop2 :
    ((max (down (pr * ((i2 - 1) ^ 2))) (max (up (wu * (i2 ^ 2))) (down (ch * (i2 ^ 2))))) : Q) < ((up (trim * (down (pr * (i2 ^ 2))))) : Q) ∧
    ((up (trim * (down (pr * (i2 ^ 2))))) : Q) < ((down (pr * (i2 ^ 2))) : Q) ∧
    ((down (pr * (i2 ^ 2))) : Q) < ((min (2 * (up (wl * (i2 ^ 2)))) oldLo) : Q) ∧
    (eb : Q) < ((down (ch * (i2 ^ 2))) : Q) ∧
    (((down (ch * (i2 ^ 2))) + 6) : Q) ≤ ((up (wl * (i2 ^ 2))) : Q) ∧
    ((513 * (down (ch * (i2 ^ 2)))) : Q) < ((255 * ((oldLo + (up (wl * (i2 ^ 2)))) - (down (pr * (i2 ^ 2))))) : Q) := by decide +kernel

theorem sampleDepth2 :
    afterShrink 305 e2.floor.toNat = 0 ∧
    0 < afterShrink 304 e2.floor.toNat := by decide +kernel

def i3 : Q := (m / 8)
def e3 : Q := ((down (ch * (i3 ^ 2))) - eb)
theorem sampleTop3 :
    ((max (down (pr * ((i3 - 1) ^ 2))) (max (up (wu * (i3 ^ 2))) (down (ch * (i3 ^ 2))))) : Q) < ((up (trim * (down (pr * (i3 ^ 2))))) : Q) ∧
    ((up (trim * (down (pr * (i3 ^ 2))))) : Q) < ((down (pr * (i3 ^ 2))) : Q) ∧
    ((down (pr * (i3 ^ 2))) : Q) < ((min (2 * (up (wl * (i3 ^ 2)))) oldLo) : Q) ∧
    (eb : Q) < ((down (ch * (i3 ^ 2))) : Q) ∧
    (((down (ch * (i3 ^ 2))) + 6) : Q) ≤ ((up (wl * (i3 ^ 2))) : Q) ∧
    ((513 * (down (ch * (i3 ^ 2)))) : Q) < ((255 * ((oldLo + (up (wl * (i3 ^ 2)))) - (down (pr * (i3 ^ 2))))) : Q) := by decide +kernel

theorem sampleDepth3 :
    afterShrink 322 e3.floor.toNat = 0 ∧
    0 < afterShrink 321 e3.floor.toNat := by decide +kernel

def i4 : Q := (m / 2)
def e4 : Q := ((down (ch * (i4 ^ 2))) - eb)
theorem sampleTop4 :
    ((max (down (pr * ((i4 - 1) ^ 2))) (max (up (wu * (i4 ^ 2))) (down (ch * (i4 ^ 2))))) : Q) < ((up (trim * (down (pr * (i4 ^ 2))))) : Q) ∧
    ((up (trim * (down (pr * (i4 ^ 2))))) : Q) < ((down (pr * (i4 ^ 2))) : Q) ∧
    ((down (pr * (i4 ^ 2))) : Q) < ((min (2 * (up (wl * (i4 ^ 2)))) oldLo) : Q) ∧
    (eb : Q) < ((down (ch * (i4 ^ 2))) : Q) ∧
    (((down (ch * (i4 ^ 2))) + 6) : Q) ≤ ((up (wl * (i4 ^ 2))) : Q) ∧
    ((513 * (down (ch * (i4 ^ 2)))) : Q) < ((255 * ((oldLo + (up (wl * (i4 ^ 2)))) - (down (pr * (i4 ^ 2))))) : Q) := by decide +kernel

theorem sampleDepth4 :
    afterShrink 324 e4.floor.toNat = 0 ∧
    0 < afterShrink 323 e4.floor.toNat := by decide +kernel

def i5 : Q := (m - 1)
def e5 : Q := ((down (ch * (i5 ^ 2))) - eb)
theorem sampleTop5 :
    ((max (down (pr * ((i5 - 1) ^ 2))) (max (up (wu * (i5 ^ 2))) (down (ch * (i5 ^ 2))))) : Q) < ((up (trim * (down (pr * (i5 ^ 2))))) : Q) ∧
    ((up (trim * (down (pr * (i5 ^ 2))))) : Q) < ((down (pr * (i5 ^ 2))) : Q) ∧
    ((down (pr * (i5 ^ 2))) : Q) < ((min (2 * (up (wl * (i5 ^ 2)))) oldLo) : Q) ∧
    (eb : Q) < ((down (ch * (i5 ^ 2))) : Q) ∧
    (((down (ch * (i5 ^ 2))) + 6) : Q) ≤ ((up (wl * (i5 ^ 2))) : Q) ∧
    ((513 * (down (ch * (i5 ^ 2)))) : Q) < ((255 * ((oldLo + (up (wl * (i5 ^ 2)))) - (down (pr * (i5 ^ 2))))) : Q) := by decide +kernel

theorem sampleDepth5 :
    afterShrink 326 e5.floor.toNat = 0 ∧
    0 < afterShrink 325 e5.floor.toNat := by decide +kernel

def i6 : Q := m
def e6 : Q := ((down (ch * (i6 ^ 2))) - eb)
theorem sampleTop6 :
    ((max (down (pr * ((i6 - 1) ^ 2))) (max (up (wu * (i6 ^ 2))) (down (ch * (i6 ^ 2))))) : Q) < ((up (trim * (down (pr * (i6 ^ 2))))) : Q) ∧
    ((up (trim * (down (pr * (i6 ^ 2))))) : Q) < ((down (pr * (i6 ^ 2))) : Q) ∧
    ((down (pr * (i6 ^ 2))) : Q) < ((min (2 * (up (wl * (i6 ^ 2)))) oldLo) : Q) ∧
    (eb : Q) < ((down (ch * (i6 ^ 2))) : Q) ∧
    (((down (ch * (i6 ^ 2))) + 6) : Q) ≤ ((up (wl * (i6 ^ 2))) : Q) ∧
    ((513 * (down (ch * (i6 ^ 2)))) : Q) < ((255 * ((oldLo + (up (wl * (i6 ^ 2)))) - (down (pr * (i6 ^ 2))))) : Q) := by decide +kernel

theorem sampleDepth6 :
    afterShrink 326 e6.floor.toNat = 0 ∧
    0 < afterShrink 325 e6.floor.toNat := by decide +kernel

def moment : Q := ((((327 + 2) + 38) + 10) ^ 3)
def firstBits : Q := (down (x * oldHi))
def secondBits : Q := (eb + (down (shrink * (firstBits - eb))))
theorem localRoots :
    ((((2 * (down (h * oldLo))) - (2 * firstBits)) - secondBits) : Q) > ((((20 * (moment ^ 2)) * dOld) * mb) : Q) ∧
    ((((2 * (up (h * oldHi))) + (10 * mb)) + 4) : Q) < ((3 * (down (x * oldLo))) : Q) ∧
    ((up (z * oldLo)) : Q) > ((up (v * eb)) : Q) ∧
    (sigma : Q) > ((((3 * (up (v * eb))) + (2 * (up (g39 * eb)))) + (((20 * (moment ^ 2)) * da) * mb)) : Q) := by decide +kernel

def bitsSmall : Q := 41
def lengthOneSmall : Q := ((down (shareOne * (bitsSmall - 1))) - 2)
def gateOneSmall : Q := (down ((muOne * lengthOneSmall) / shareOne))
theorem gateBoundsOneSmall :
    (0 : Q) ≤ (gateOneSmall : Q) ∧
    (gateOneSmall : Q) ≤ ((muOne * (bitsSmall - 1)) : Q) ∧
    (gateOneSmall : Q) < (lengthOneSmall : Q) := by decide +kernel

def lengthTwoSmall : Q := ((down (shareTwo * (bitsSmall - 1))) - 2)
def gateTwoSmall : Q := (down ((muTwo * lengthTwoSmall) / shareTwo))
theorem gateBoundsTwoSmall :
    (0 : Q) ≤ (gateTwoSmall : Q) ∧
    (gateTwoSmall : Q) ≤ ((muTwo * (bitsSmall - 1)) : Q) ∧
    (gateTwoSmall : Q) < (lengthTwoSmall : Q) := by decide +kernel

theorem rectangleSmall :
    ((bitsSmall - 6) : Q) ≤ ((lengthOneSmall + lengthTwoSmall) : Q) ∧
    ((lengthOneSmall + lengthTwoSmall) : Q) ≤ ((bitsSmall - 5) : Q) := by decide +kernel

def bitsMedium : Q := 1001
def lengthOneMedium : Q := ((down (shareOne * (bitsMedium - 1))) - 2)
def gateOneMedium : Q := (down ((muOne * lengthOneMedium) / shareOne))
theorem gateBoundsOneMedium :
    (0 : Q) ≤ (gateOneMedium : Q) ∧
    (gateOneMedium : Q) ≤ ((muOne * (bitsMedium - 1)) : Q) ∧
    (gateOneMedium : Q) < (lengthOneMedium : Q) := by decide +kernel

def lengthTwoMedium : Q := ((down (shareTwo * (bitsMedium - 1))) - 2)
def gateTwoMedium : Q := (down ((muTwo * lengthTwoMedium) / shareTwo))
theorem gateBoundsTwoMedium :
    (0 : Q) ≤ (gateTwoMedium : Q) ∧
    (gateTwoMedium : Q) ≤ ((muTwo * (bitsMedium - 1)) : Q) ∧
    (gateTwoMedium : Q) < (lengthTwoMedium : Q) := by decide +kernel

theorem rectangleMedium :
    ((bitsMedium - 6) : Q) ≤ ((lengthOneMedium + lengthTwoMedium) : Q) ∧
    ((lengthOneMedium + lengthTwoMedium) : Q) ≤ ((bitsMedium - 5) : Q) := by decide +kernel

def bitsIntegral : Q := 1000001
def lengthOneIntegral : Q := ((down (shareOne * (bitsIntegral - 1))) - 2)
def gateOneIntegral : Q := (down ((muOne * lengthOneIntegral) / shareOne))
theorem gateBoundsOneIntegral :
    (0 : Q) ≤ (gateOneIntegral : Q) ∧
    (gateOneIntegral : Q) ≤ ((muOne * (bitsIntegral - 1)) : Q) ∧
    (gateOneIntegral : Q) < (lengthOneIntegral : Q) := by decide +kernel

def lengthTwoIntegral : Q := ((down (shareTwo * (bitsIntegral - 1))) - 2)
def gateTwoIntegral : Q := (down ((muTwo * lengthTwoIntegral) / shareTwo))
theorem gateBoundsTwoIntegral :
    (0 : Q) ≤ (gateTwoIntegral : Q) ∧
    (gateTwoIntegral : Q) ≤ ((muTwo * (bitsIntegral - 1)) : Q) ∧
    (gateTwoIntegral : Q) < (lengthTwoIntegral : Q) := by decide +kernel

theorem rectangleIntegral :
    ((bitsIntegral - 6) : Q) ≤ ((lengthOneIntegral + lengthTwoIntegral) : Q) ∧
    ((lengthOneIntegral + lengthTwoIntegral) : Q) ≤ ((bitsIntegral - 5) : Q) := by decide +kernel

def bitsLarge : Q := n
def lengthOneLarge : Q := ((down (shareOne * (bitsLarge - 1))) - 2)
def gateOneLarge : Q := (down ((muOne * lengthOneLarge) / shareOne))
theorem gateBoundsOneLarge :
    (0 : Q) ≤ (gateOneLarge : Q) ∧
    (gateOneLarge : Q) ≤ ((muOne * (bitsLarge - 1)) : Q) ∧
    (gateOneLarge : Q) < (lengthOneLarge : Q) := by decide +kernel

def lengthTwoLarge : Q := ((down (shareTwo * (bitsLarge - 1))) - 2)
def gateTwoLarge : Q := (down ((muTwo * lengthTwoLarge) / shareTwo))
theorem gateBoundsTwoLarge :
    (0 : Q) ≤ (gateTwoLarge : Q) ∧
    (gateTwoLarge : Q) ≤ ((muTwo * (bitsLarge - 1)) : Q) ∧
    (gateTwoLarge : Q) < (lengthTwoLarge : Q) := by decide +kernel

theorem rectangleLarge :
    ((bitsLarge - 6) : Q) ≤ ((lengthOneLarge + lengthTwoLarge) : Q) ∧
    ((lengthOneLarge + lengthTwoLarge) : Q) ≤ ((bitsLarge - 5) : Q) := by decide +kernel

theorem symbolicBits :
    (((3 * ((2 ^ 30) / 4)) + 31) : Q) < ((2 ^ 30) : Q) ∧
    ((2 ^ 30) : Q) < (((3 * (((2 ^ 30) / 2) - 1)) - 3) : Q) ∧
    (((2 ^ 30) - 58) : Q) > (4 : Q) ∧
    ((((2 ^ 30) / 2) - 41) : Q) > (23 : Q) ∧
    ((((2 ^ 30) / 4) - 19) : Q) > ((24 * m) : Q) := by decide +kernel

theorem minimumMean :
    (area10 : Q) = ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area10 : Q) > (0 : Q) ∧
    (area01 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area02 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area03 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area04 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area05 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area06 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area07 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area08 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area09 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area11 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area12 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area13 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area14 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area15 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area16 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area17 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area18 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area19 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area20 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area21 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area22 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area23 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area24 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area25 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area26 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area27 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area28 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area29 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area30 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area31 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area32 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area33 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area34 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area35 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area36 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area37 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area38 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (area39 : Q) ≥ ((15625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) := by decide +kernel

theorem minimumVariance :
    (((((2 * g10) - debit10) * b) - ra) : Q) = ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g10) - debit10) * b) - ra) : Q) > (0 : Q) ∧
    (((((2 * g01) - debit01) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g02) - debit02) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g03) - debit03) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g04) - debit04) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g05) - debit05) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g06) - debit06) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g07) - debit07) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g08) - debit08) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g09) - debit09) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g11) - debit11) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g12) - debit12) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g13) - debit13) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g14) - debit14) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g15) - debit15) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g16) - debit16) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g17) - debit17) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g18) - debit18) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g19) - debit19) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g20) - debit20) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g21) - debit21) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g22) - debit22) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g23) - debit23) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g24) - debit24) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g25) - debit25) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g26) - debit26) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g27) - debit27) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g28) - debit28) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g29) - debit29) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g30) - debit30) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g31) - debit31) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g32) - debit32) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g33) - debit33) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g34) - debit34) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g35) - debit35) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g36) - debit36) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g37) - debit37) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g38) - debit38) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) ∧
    (((((2 * g39) - debit39) * b) - ra) : Q) ≥ ((1280345765625018325853291128675731171 / 1562500000000000000000000000000000000) : Q) := by decide +kernel

theorem minimumDenominator :
    ((g32 - parent32) : Q) = ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g32 - parent32) : Q) > (0 : Q) ∧
    ((g01 - parent01) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g02 - parent02) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g03 - parent03) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g04 - parent04) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g05 - parent05) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g06 - parent06) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g07 - parent07) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g08 - parent08) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g09 - parent09) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g10 - parent10) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g11 - parent11) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g12 - parent12) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g13 - parent13) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g14 - parent14) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g15 - parent15) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g16 - parent16) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g17 - parent17) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g18 - parent18) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g19 - parent19) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g20 - parent20) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g21 - parent21) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g22 - parent22) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g23 - parent23) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g24 - parent24) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g25 - parent25) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g26 - parent26) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g27 - parent27) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g28 - parent28) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g29 - parent29) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g30 - parent30) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g31 - parent31) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g33 - parent33) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g34 - parent34) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g35 - parent35) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g36 - parent36) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g37 - parent37) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g38 - parent38) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) ∧
    ((g39 - parent39) : Q) ≥ ((1250007551885828322578849 / 125000000000000000000000000000000) : Q) := by decide +kernel

theorem minimumWidth :
    (((2 * parent00) - g01) : Q) = ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent00) - g01) : Q) > (0 : Q) ∧
    (((2 * parent01) - g02) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent02) - g03) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent03) - g04) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent04) - g05) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent05) - g06) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent06) - g07) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent07) - g08) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent08) - g09) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent09) - g10) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent10) - g11) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent11) - g12) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent12) - g13) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent13) - g14) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent14) - g15) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent15) - g16) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent16) - g17) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent17) - g18) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent18) - g19) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent19) - g20) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent20) - g21) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent21) - g22) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent22) - g23) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent23) - g24) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent24) - g25) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent25) - g26) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent26) - g27) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent27) - g28) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent28) - g29) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent29) - g30) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent30) - g31) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent31) - g32) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent32) - g33) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent33) - g34) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent34) - g35) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent35) - g36) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent36) - g37) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent37) - g38) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) ∧
    (((2 * parent38) - g39) : Q) ≥ ((53609629645529168399 / 62500000000000000000) : Q) := by decide +kernel

theorem minimumParent :
    (((2 * parent10) - parent11) : Q) = ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent10) - parent11) : Q) > (0 : Q) ∧
    (((2 * parent00) - parent01) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent01) - parent02) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent02) - parent03) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent03) - parent04) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent04) - parent05) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent05) - parent06) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent06) - parent07) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent07) - parent08) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent08) - parent09) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent09) - parent10) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent11) - parent12) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent12) - parent13) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent13) - parent14) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent14) - parent15) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent15) - parent16) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent16) - parent17) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent17) - parent18) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent18) - parent19) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent19) - parent20) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent20) - parent21) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent21) - parent22) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent22) - parent23) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent23) - parent24) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent24) - parent25) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent25) - parent26) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent26) - parent27) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent27) - parent28) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent28) - parent29) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent29) - parent30) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent30) - parent31) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent31) - parent32) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent32) - parent33) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent33) - parent34) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent34) - parent35) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent35) - parent36) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent36) - parent37) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent37) - parent38) : Q) ≥ ((36007736791 / 40000000000) : Q) ∧
    (((2 * parent38) - parent39) : Q) ≥ ((36007736791 / 40000000000) : Q) := by decide +kernel

theorem minimumPoint :
    (((((36 * ka) / 25) - pt01) - xi) : Q) = ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt01) - xi) : Q) > (0 : Q) ∧
    (((((36 * ka) / 25) - pt02) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt03) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt04) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt05) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt06) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt07) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt08) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt09) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt10) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt11) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt12) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt13) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt14) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt15) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt16) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt17) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt18) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt19) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt20) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt21) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt22) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt23) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt24) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt25) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt26) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt27) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt28) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt29) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt30) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt31) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt32) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt33) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt34) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt35) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt36) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt37) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt38) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) ∧
    (((((36 * ka) / 25) - pt39) - xi) : Q) ≥ ((72406419182866666157 / 58081944610900000000) : Q) := by decide +kernel

theorem minimumJoint :
    (((((25 * ka) / 12) - j) - xi) : Q) = ((991377031936858332211 / 522737501498100000000) : Q) ∧
    (((((25 * ka) / 12) - j) - xi) : Q) > (0 : Q) := by decide +kernel

theorem minimumEndpoint :
    (((g01 * b) / ka) : Q) = ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g01 * b) / ka) : Q) > (0 : Q) ∧
    (((g02 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g03 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g04 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g05 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g06 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g07 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g08 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g09 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g10 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g11 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g12 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g13 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g14 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g15 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g16 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g17 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g18 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g19 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g20 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g21 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g22 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g23 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g24 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g25 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g26 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g27 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g28 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g29 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g30 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g31 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g32 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g33 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g34 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g35 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g36 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g37 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g38 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) ∧
    (((g39 * b) / ka) : Q) ≥ ((5290384156903927216940901976270971783 / 7812500000000000000000000000000000000) : Q) := by decide +kernel

theorem minimumPeriod :
    ((((15 * (1 + ((g01 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) = ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g01 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((g02 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g03 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g04 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g05 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g06 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g07 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g08 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g09 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g10 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g11 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g12 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g13 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g14 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g15 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g16 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g17 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g18 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g19 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g20 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g21 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g22 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g23 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g24 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g25 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g26 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g27 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g28 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g29 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g30 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g31 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g32 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g33 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g34 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g35 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g36 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g37 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g38 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g39 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((15871152470711781650822705928812915349 / 125000000000000000000000000000000000000) : Q) := by decide +kernel

theorem minimumHeight :
    (((15 / 4) - (1 / (ka ^ 3))) : Q) = ((53303365843096072783059098023729028217 / 15625000000000000000000000000000000000) : Q) ∧
    (((15 / 4) - (1 / (ka ^ 3))) : Q) > (0 : Q) := by decide +kernel

theorem minimumMask :
    ((b - ra) : Q) = ((28871979 / 50000000) : Q) ∧
    ((b - ra) : Q) > (0 : Q) := by decide +kernel

theorem minimumRadius :
    ((((8 * parent00) * b) - (2 * pt01)) : Q) = ((129144937 / 25000000) : Q) ∧
    ((((8 * parent00) * b) - (2 * pt01)) : Q) > (0 : Q) ∧
    ((((8 * parent01) * b) - (2 * pt02)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent02) * b) - (2 * pt03)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent03) * b) - (2 * pt04)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent04) * b) - (2 * pt05)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent05) * b) - (2 * pt06)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent06) * b) - (2 * pt07)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent07) * b) - (2 * pt08)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent08) * b) - (2 * pt09)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent09) * b) - (2 * pt10)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent10) * b) - (2 * pt11)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent11) * b) - (2 * pt12)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent12) * b) - (2 * pt13)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent13) * b) - (2 * pt14)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent14) * b) - (2 * pt15)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent15) * b) - (2 * pt16)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent16) * b) - (2 * pt17)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent17) * b) - (2 * pt18)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent18) * b) - (2 * pt19)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent19) * b) - (2 * pt20)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent20) * b) - (2 * pt21)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent21) * b) - (2 * pt22)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent22) * b) - (2 * pt23)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent23) * b) - (2 * pt24)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent24) * b) - (2 * pt25)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent25) * b) - (2 * pt26)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent26) * b) - (2 * pt27)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent27) * b) - (2 * pt28)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent28) * b) - (2 * pt29)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent29) * b) - (2 * pt30)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent30) * b) - (2 * pt31)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent31) * b) - (2 * pt32)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent32) * b) - (2 * pt33)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent33) * b) - (2 * pt34)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent34) * b) - (2 * pt35)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent35) * b) - (2 * pt36)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent36) * b) - (2 * pt37)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent37) * b) - (2 * pt38)) : Q) ≥ ((129144937 / 25000000) : Q) ∧
    ((((8 * parent38) * b) - (2 * pt39)) : Q) ≥ ((129144937 / 25000000) : Q) := by decide +kernel

theorem printedFieldGuard01 :
    ((((((2 * width) - 1) * b) - nearJoint) - (2 * xi)) : Q) = ((1 / 100000000) : Q) ∧
    ((((((2 * width) - 1) * b) - nearJoint) - (2 * xi)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard02 :
    ((width - 1) : Q) = ((4082783857439822666297 / 28702523709241425920000) : Q) ∧
    ((width - 1) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard03 :
    ((slope - shrink) : Q) = ((19 / 100) : Q) ∧
    ((slope - shrink) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard04 :
    (((2 * slope) - 1) : Q) = ((1 / 50) : Q) ∧
    (((2 * slope) - 1) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard05 :
    (((((2 * width) - 1) * b) - ((1 + (slope * x)) * rho)) : Q) = ((277423676017540074159267779488199 / 430537855638621388800000000000000) : Q) ∧
    (((((2 * width) - 1) * b) - ((1 + (slope * x)) * rho)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard06 :
    ((b - (rho / v)) : Q) = ((69807487593357427 / 82070490854400000) : Q) ∧
    ((b - (rho / v)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard07 :
    (((shrink * (width + ((1 + (2 * h)) / ((k ^ 2) * b)))) - slope) : Q) = ((1202517975985627501794027019 / 2253775978881591590912000000) : Q) ∧
    (((shrink * (width + ((1 + (2 * h)) / ((k ^ 2) * b)))) - slope) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard08 :
    ((h - (slope * x)) : Q) = ((8546695327606970595729639213 / 32768000000000000000000000000) : Q) ∧
    ((h - (slope * x)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard09 :
    ((((255 * (1 - h)) - (513 * x)) / 512) : Q) = ((589308114948956404400319 / 167772160000000000000000000000) : Q) ∧
    ((((255 * (1 - h)) - (513 * x)) / 512) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard10 :
    (((15 - (33 * x)) / 32) : Q) = ((1745612345829904192818590079 / 10485760000000000000000000000) : Q) ∧
    (((15 - (33 * x)) / 32) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard11 :
    ((((2 * h) / (k ^ 3)) + ((width * b) / k)) : Q) = ((60197851124895101411197 / 33916072009316433920000) : Q) ∧
    ((((2 * h) / (k ^ 3)) + ((width * b) / k)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard12 :
    ((((15 * ((1 + (2 * h)) + ((width * b) * (k ^ 2)))) - 33) / (32 * (k ^ 3))) : Q) = ((1516105863645717639477441057 / 5454138504819801824690176000) : Q) ∧
    ((((15 * ((1 + (2 * h)) + ((width * b) * (k ^ 2)))) - 33) / (32 * (k ^ 3))) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard13 :
    (((15 / 4) - ((1 + (2 * h)) / (k ^ 3))) : Q) = ((3255196131525694225499 / 1663496274405805260800) : Q) ∧
    (((15 / 4) - ((1 + (2 * h)) / (k ^ 3))) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard14 :
    (((1 / 2) - h) : Q) = ((293885102503924497499 / 3276800000000000000000) : Q) ∧
    (((1 / 2) - h) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard15 :
    (((2 * h) - ((2 + shrink) * x)) : Q) = ((575892032499801531759745827 / 4096000000000000000000000000) : Q) ∧
    (((2 * h) - ((2 + shrink) * x)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard16 :
    ((((2 * h) - z) / (m ^ 2)) : Q) = ((102578338235301 / 112589990684262400000000000000000) : Q) ∧
    ((((2 * h) - z) / (m ^ 2)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard17 :
    ((((2 * h) - x) / (m ^ 2)) : Q) = ((172854868766787954828036063 / 22517998136852480000000000000000000000) : Q) ∧
    ((((2 * h) - x) / (m ^ 2)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard18 :
    (((((36 * k) / 25) - nearPoint) - xi) : Q) = ((763676166463780220186532341 / 2152689278193106944000000000) : Q) ∧
    (((((36 * k) / 25) - nearPoint) - xi) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard19 :
    (((((25 * k) / 12) - nearJoint) - xi) : Q) = ((50685588905271724863829 / 50616973787136000000000) : Q) ∧
    (((((25 * k) / 12) - nearJoint) - xi) : Q) > (0 : Q) := by decide +kernel

#print axioms fieldGuards
#print axioms gridGuards
#print axioms nearRawPrice
#print axioms farRawPrice
#print axioms topRawPrice
#print axioms nearTestPrice
#print axioms trialDivisionPrice
#print axioms assemblyPrice
#print axioms dependencePrice
#print axioms productsPrice
#print axioms shortProbesPrice
#print axioms retainedSignsPrice
#print axioms expandedSignsPrice
#print axioms admissionsPrice
#print axioms splitBatchPrice
#print axioms farLedgerBracket
#print axioms farLedgerTestPrice
#print axioms farCheckerBracket
#print axioms farCheckerTestPrice
#print axioms farAuditBracket
#print axioms farAuditTestPrice
#print axioms farIndependentBracket
#print axioms farIndependentTestPrice
#print axioms topLedgerBracket
#print axioms topLedgerTestPrice
#print axioms topCheckerBracket
#print axioms topCheckerTestPrice
#print axioms topAuditBracket
#print axioms topAuditTestPrice
#print axioms topIndependentBracket
#print axioms topIndependentTestPrice
#print axioms allocationOne
#print axioms allocationTwo
#print axioms drawsPrice
#print axioms harvestOnePrice
#print axioms timerOnePrice
#print axioms harvestTwoPrice
#print axioms timerTwoPrice
#print axioms privateGuards
#print axioms runner
#print axioms oldMaximum
#print axioms dOldOdd
#print axioms daOdd
#print axioms commonAux
#print axioms parentStep01
#print axioms guards01
#print axioms raw01Price
#print axioms recognition01Price
#print axioms wRounded01
#print axioms wcRounded01
#print axioms wpRounded01
#print axioms rounded01
#print axioms parentStep02
#print axioms guards02
#print axioms raw02Price
#print axioms recognition02Price
#print axioms wRounded02
#print axioms wcRounded02
#print axioms wpRounded02
#print axioms rounded02
#print axioms parentStep03
#print axioms guards03
#print axioms raw03Price
#print axioms recognition03Price
#print axioms wRounded03
#print axioms wcRounded03
#print axioms wpRounded03
#print axioms rounded03
#print axioms parentStep04
#print axioms guards04
#print axioms raw04Price
#print axioms recognition04Price
#print axioms wRounded04
#print axioms wcRounded04
#print axioms wpRounded04
#print axioms rounded04
#print axioms parentStep05
#print axioms guards05
#print axioms raw05Price
#print axioms recognition05Price
#print axioms wRounded05
#print axioms wcRounded05
#print axioms wpRounded05
#print axioms rounded05
#print axioms parentStep06
#print axioms guards06
#print axioms raw06Price
#print axioms recognition06Price
#print axioms wRounded06
#print axioms wcRounded06
#print axioms wpRounded06
#print axioms rounded06
#print axioms parentStep07
#print axioms guards07
#print axioms raw07Price
#print axioms recognition07Price
#print axioms wRounded07
#print axioms wcRounded07
#print axioms wpRounded07
#print axioms rounded07
#print axioms parentStep08
#print axioms guards08
#print axioms raw08Price
#print axioms recognition08Price
#print axioms wRounded08
#print axioms wcRounded08
#print axioms wpRounded08
#print axioms rounded08
#print axioms parentStep09
#print axioms guards09
#print axioms raw09Price
#print axioms recognition09Price
#print axioms wRounded09
#print axioms wcRounded09
#print axioms wpRounded09
#print axioms rounded09
#print axioms parentStep10
#print axioms guards10
#print axioms raw10Price
#print axioms recognition10Price
#print axioms wRounded10
#print axioms wcRounded10
#print axioms wpRounded10
#print axioms rounded10
#print axioms parentStep11
#print axioms guards11
#print axioms raw11Price
#print axioms recognition11Price
#print axioms wRounded11
#print axioms wcRounded11
#print axioms wpRounded11
#print axioms rounded11
#print axioms parentStep12
#print axioms guards12
#print axioms raw12Price
#print axioms recognition12Price
#print axioms wRounded12
#print axioms wcRounded12
#print axioms wpRounded12
#print axioms rounded12
#print axioms parentStep13
#print axioms guards13
#print axioms raw13Price
#print axioms recognition13Price
#print axioms wRounded13
#print axioms wcRounded13
#print axioms wpRounded13
#print axioms rounded13
#print axioms parentStep14
#print axioms guards14
#print axioms raw14Price
#print axioms recognition14Price
#print axioms wRounded14
#print axioms wcRounded14
#print axioms wpRounded14
#print axioms rounded14
#print axioms parentStep15
#print axioms guards15
#print axioms raw15Price
#print axioms recognition15Price
#print axioms wRounded15
#print axioms wcRounded15
#print axioms wpRounded15
#print axioms rounded15
#print axioms parentStep16
#print axioms guards16
#print axioms raw16Price
#print axioms recognition16Price
#print axioms wRounded16
#print axioms wcRounded16
#print axioms wpRounded16
#print axioms rounded16
#print axioms parentStep17
#print axioms guards17
#print axioms raw17Price
#print axioms recognition17Price
#print axioms wRounded17
#print axioms wcRounded17
#print axioms wpRounded17
#print axioms rounded17
#print axioms parentStep18
#print axioms guards18
#print axioms raw18Price
#print axioms recognition18Price
#print axioms wRounded18
#print axioms wcRounded18
#print axioms wpRounded18
#print axioms rounded18
#print axioms parentStep19
#print axioms guards19
#print axioms raw19Price
#print axioms recognition19Price
#print axioms wRounded19
#print axioms wcRounded19
#print axioms wpRounded19
#print axioms rounded19
#print axioms parentStep20
#print axioms guards20
#print axioms raw20Price
#print axioms recognition20Price
#print axioms wRounded20
#print axioms wcRounded20
#print axioms wpRounded20
#print axioms rounded20
#print axioms parentStep21
#print axioms guards21
#print axioms raw21Price
#print axioms recognition21Price
#print axioms wRounded21
#print axioms wcRounded21
#print axioms wpRounded21
#print axioms rounded21
#print axioms parentStep22
#print axioms guards22
#print axioms raw22Price
#print axioms recognition22Price
#print axioms wRounded22
#print axioms wcRounded22
#print axioms wpRounded22
#print axioms rounded22
#print axioms parentStep23
#print axioms guards23
#print axioms raw23Price
#print axioms recognition23Price
#print axioms wRounded23
#print axioms wcRounded23
#print axioms wpRounded23
#print axioms rounded23
#print axioms parentStep24
#print axioms guards24
#print axioms raw24Price
#print axioms recognition24Price
#print axioms wRounded24
#print axioms wcRounded24
#print axioms wpRounded24
#print axioms rounded24
#print axioms parentStep25
#print axioms guards25
#print axioms raw25Price
#print axioms recognition25Price
#print axioms wRounded25
#print axioms wcRounded25
#print axioms wpRounded25
#print axioms rounded25
#print axioms parentStep26
#print axioms guards26
#print axioms raw26Price
#print axioms recognition26Price
#print axioms wRounded26
#print axioms wcRounded26
#print axioms wpRounded26
#print axioms rounded26
#print axioms parentStep27
#print axioms guards27
#print axioms raw27Price
#print axioms recognition27Price
#print axioms wRounded27
#print axioms wcRounded27
#print axioms wpRounded27
#print axioms rounded27
#print axioms parentStep28
#print axioms guards28
#print axioms raw28Price
#print axioms recognition28Price
#print axioms wRounded28
#print axioms wcRounded28
#print axioms wpRounded28
#print axioms rounded28
#print axioms parentStep29
#print axioms guards29
#print axioms raw29Price
#print axioms recognition29Price
#print axioms wRounded29
#print axioms wcRounded29
#print axioms wpRounded29
#print axioms rounded29
#print axioms parentStep30
#print axioms guards30
#print axioms raw30Price
#print axioms recognition30Price
#print axioms wRounded30
#print axioms wcRounded30
#print axioms wpRounded30
#print axioms rounded30
#print axioms parentStep31
#print axioms guards31
#print axioms raw31Price
#print axioms recognition31Price
#print axioms wRounded31
#print axioms wcRounded31
#print axioms wpRounded31
#print axioms rounded31
#print axioms parentStep32
#print axioms guards32
#print axioms raw32Price
#print axioms recognition32Price
#print axioms wRounded32
#print axioms wcRounded32
#print axioms wpRounded32
#print axioms rounded32
#print axioms parentStep33
#print axioms guards33
#print axioms raw33Price
#print axioms recognition33Price
#print axioms wRounded33
#print axioms wcRounded33
#print axioms wpRounded33
#print axioms rounded33
#print axioms parentStep34
#print axioms guards34
#print axioms raw34Price
#print axioms recognition34Price
#print axioms wRounded34
#print axioms wcRounded34
#print axioms wpRounded34
#print axioms rounded34
#print axioms parentStep35
#print axioms guards35
#print axioms raw35Price
#print axioms recognition35Price
#print axioms wRounded35
#print axioms wcRounded35
#print axioms wpRounded35
#print axioms rounded35
#print axioms parentStep36
#print axioms guards36
#print axioms raw36Price
#print axioms recognition36Price
#print axioms wRounded36
#print axioms wcRounded36
#print axioms wpRounded36
#print axioms rounded36
#print axioms parentStep37
#print axioms guards37
#print axioms raw37Price
#print axioms recognition37Price
#print axioms wRounded37
#print axioms wcRounded37
#print axioms wpRounded37
#print axioms rounded37
#print axioms parentStep38
#print axioms guards38
#print axioms raw38Price
#print axioms recognition38Price
#print axioms wRounded38
#print axioms wcRounded38
#print axioms wpRounded38
#print axioms rounded38
#print axioms entryCutoff
#print axioms guards39
#print axioms raw39Price
#print axioms recognition39Price
#print axioms wRounded39
#print axioms wcRounded39
#print axioms wpRounded39
#print axioms rounded39
#print axioms leastArea
#print axioms allFirstBands
#print axioms allSecondBands
#print axioms roundMaximum
#print axioms roundedTopGuards
#print axioms roundedNear
#print axioms roundedFar
#print axioms breakpoint1
#print axioms breakpoint2
#print axioms breakpoint3
#print axioms breakpoint4
#print axioms breakpoint5
#print axioms sampleTop1
#print axioms sampleDepth1
#print axioms sampleTop2
#print axioms sampleDepth2
#print axioms sampleTop3
#print axioms sampleDepth3
#print axioms sampleTop4
#print axioms sampleDepth4
#print axioms sampleTop5
#print axioms sampleDepth5
#print axioms sampleTop6
#print axioms sampleDepth6
#print axioms localRoots
#print axioms gateBoundsOneSmall
#print axioms gateBoundsTwoSmall
#print axioms rectangleSmall
#print axioms gateBoundsOneMedium
#print axioms gateBoundsTwoMedium
#print axioms rectangleMedium
#print axioms gateBoundsOneIntegral
#print axioms gateBoundsTwoIntegral
#print axioms rectangleIntegral
#print axioms gateBoundsOneLarge
#print axioms gateBoundsTwoLarge
#print axioms rectangleLarge
#print axioms symbolicBits
#print axioms minimumMean
#print axioms minimumVariance
#print axioms minimumDenominator
#print axioms minimumWidth
#print axioms minimumParent
#print axioms minimumPoint
#print axioms minimumJoint
#print axioms minimumEndpoint
#print axioms minimumPeriod
#print axioms minimumHeight
#print axioms minimumMask
#print axioms minimumRadius
#print axioms printedFieldGuard01
#print axioms printedFieldGuard02
#print axioms printedFieldGuard03
#print axioms printedFieldGuard04
#print axioms printedFieldGuard05
#print axioms printedFieldGuard06
#print axioms printedFieldGuard07
#print axioms printedFieldGuard08
#print axioms printedFieldGuard09
#print axioms printedFieldGuard10
#print axioms printedFieldGuard11
#print axioms printedFieldGuard12
#print axioms printedFieldGuard13
#print axioms printedFieldGuard14
#print axioms printedFieldGuard15
#print axioms printedFieldGuard16
#print axioms printedFieldGuard17
#print axioms printedFieldGuard18
#print axioms printedFieldGuard19
end Round44
