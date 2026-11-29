import Ledger

open Ledger
namespace Round41
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def b : Q := (84434021 / 100000000)
def k : Q := (101385783 / 100000000)
def t : Q := (2952249 / 4000000)
def xi : Q := (1 / 10000000000)
def scalar : Q := (1767766953 / 2500000000)
def ratio : Q := (7 / 10)
def m : Q := 268435456
def v : Q := 1073741824
def grid : Q := 100000000000000
def cap : Q := (19457 / 10000)
def timer : Q := (1945711 / 1000000)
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
def inner : Q := (194571 / 100000)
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
    (((2 * h) - ((2 + shrink) * x)) : Q) > ((15 / 100) : Q) ∧
    ((1 / 2) : Q) > (h : Q) ∧
    ((15 / 4) : Q) > (((1 + (2 * h)) / (k ^ 3)) : Q) ∧
    ((((255 * (1 - h)) - (513 * x)) / 512) : Q) > ((12 / 10000) : Q) ∧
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
    ((cap - nearRaw) : Q) = ((358049305529228453626772927 / 11028235573474621038526464000000000) : Q) := by decide +kernel

def farRaw : Q := (pad + farJoint)
theorem farRawPrice :
    (farRaw : Q) < (cap : Q) ∧
    ((cap - farRaw) : Q) = ((127702804176854715829433871726859667 / 1103000343500682874941603840000000000) : Q) := by decide +kernel

def topRaw : Q := (pad + topJoint)
theorem topRawPrice :
    (topRaw : Q) < (cap : Q) ∧
    ((cap - topRaw) : Q) = ((29428230547032785791950721 / 128406139963851645000000000) : Q) := by decide +kernel

def nearTest : Q := (pad + nearPoint)
theorem nearTestPrice :
    (nearTest : Q) < (cap : Q) ∧
    ((cap - nearTest) : Q) = ((30569224534590291367320471480549467 / 931158274003703195733985270431744000000000) : Q) := by decide +kernel

def trialDivision : Q := b
theorem trialDivisionPrice :
    (trialDivision : Q) < (cap : Q) ∧
    ((cap - trialDivision) : Q) = ((110135979 / 100000000) : Q) := by decide +kernel

def assembly : Q := (2 * b)
theorem assemblyPrice :
    (assembly : Q) < (cap : Q) ∧
    ((cap - assembly) : Q) = ((12850979 / 50000000) : Q) := by decide +kernel

def dependence : Q := (2 * b)
theorem dependencePrice :
    (dependence : Q) < (cap : Q) ∧
    ((cap - dependence) : Q) = ((12850979 / 50000000) : Q) := by decide +kernel

def products : Q := ((35 * b) / 17)
theorem productsPrice :
    (products : Q) < (cap : Q) ∧
    ((cap - products) : Q) = ((70499853 / 340000000) : Q) := by decide +kernel

def shortProbes : Q := 0
theorem shortProbesPrice :
    (shortProbes : Q) < (cap : Q) ∧
    ((cap - shortProbes) : Q) = ((19457 / 10000) : Q) := by decide +kernel

def retainedSigns : Q := b
theorem retainedSignsPrice :
    (retainedSigns : Q) < (cap : Q) ∧
    ((cap - retainedSigns) : Q) = ((110135979 / 100000000) : Q) := by decide +kernel

def expandedSigns : Q := (2 * b)
theorem expandedSignsPrice :
    (expandedSigns : Q) < (cap : Q) ∧
    ((cap - expandedSigns) : Q) = ((12850979 / 50000000) : Q) := by decide +kernel

def admissions : Q := offset
theorem admissionsPrice :
    (admissions : Q) < (cap : Q) ∧
    ((cap - admissions) : Q) = ((11013597899 / 10000000000) : Q) := by decide +kernel

def splitBatch : Q := 0
theorem splitBatchPrice :
    (splitBatch : Q) < (cap : Q) ∧
    ((cap - splitBatch) : Q) = ((19457 / 10000) : Q) := by decide +kernel

def farRad : Q := (((2 * shrink) * x) / (3 * k))
def farLedgerHi : Q := (123501436338361 / 500000000000000)
theorem farLedgerBracket :
    ((farLedgerHi - (1 / 1000000000000000)) : Q) ≥ (0 : Q) ∧
    (((farLedgerHi - (1 / 1000000000000000)) ^ 2) : Q) ≤ (farRad : Q) ∧
    (farRad : Q) < ((farLedgerHi ^ 2) : Q) := by decide +kernel

def farLedgerTest : Q := ((pad + farPoint) + ((201 / 100) * farLedgerHi))
theorem farLedgerTestPrice :
    (farLedgerTest : Q) < (cap : Q) ∧
    ((cap - farLedgerTest) : Q) = ((3313602176614439 / 50000000000000000) : Q) := by decide +kernel

def farCheckerHi : Q := (284774923608659059 / 1152921504606846976)
theorem farCheckerBracket :
    ((farCheckerHi - (1 / 18446744073709551616)) : Q) ≥ (0 : Q) ∧
    (((farCheckerHi - (1 / 18446744073709551616)) ^ 2) : Q) ≤ (farRad : Q) ∧
    (farRad : Q) < ((farCheckerHi ^ 2) : Q) := by decide +kernel

def farCheckerTest : Q := ((pad + farPoint) + ((201 / 100) * farCheckerHi))
theorem farCheckerTestPrice :
    (farCheckerTest : Q) < (cap : Q) ∧
    ((cap - farCheckerTest) : Q) = ((2984627505571027030419733 / 45035996273704960000000000) : Q) := by decide +kernel

def farAuditHi : Q := (19569583737921423372425104361 / 79228162514264337593543950336)
theorem farAuditBracket :
    ((farAuditHi - (1 / 79228162514264337593543950336)) : Q) ≥ (0 : Q) ∧
    (((farAuditHi - (1 / 79228162514264337593543950336)) ^ 2) : Q) ≤ (farRad : Q) ∧
    (farRad : Q) < ((farAuditHi ^ 2) : Q) := by decide +kernel

def farAuditTest : Q := ((pad + farPoint) + ((201 / 100) * farAuditHi))
theorem farAuditTestPrice :
    (farAuditTest : Q) < (cap : Q) ∧
    ((cap - farAuditTest) : Q) = ((205102040434713902466028842014690863 / 3094850098213450687247810560000000000) : Q) := by decide +kernel

def topRad : Q := ((2 * x) / (3 * k))
def topLedgerHi : Q := (109160878901417 / 250000000000000)
theorem topLedgerBracket :
    ((topLedgerHi - (1 / 1000000000000000)) : Q) ≥ (0 : Q) ∧
    (((topLedgerHi - (1 / 1000000000000000)) ^ 2) : Q) ≤ (topRad : Q) ∧
    (topRad : Q) < ((topLedgerHi ^ 2) : Q) := by decide +kernel

def topLedgerTest : Q := ((pad + topPoint) + ((2 * scalar) * topLedgerHi))
theorem topLedgerTestPrice :
    (topLedgerTest : Q) < (cap : Q) ∧
    ((cap - topLedgerTest) : Q) = ((2325673960980577693193 / 2187500000000000000000000) : Q) := by decide +kernel

def topCheckerHi : Q := (4027325591911277359 / 9223372036854775808)
theorem topCheckerBracket :
    ((topCheckerHi - (1 / 18446744073709551616)) : Q) ≥ (0 : Q) ∧
    (((topCheckerHi - (1 / 18446744073709551616)) ^ 2) : Q) ≤ (topRad : Q) ∧
    (topRad : Q) < ((topCheckerHi ^ 2) : Q) := by decide +kernel

def topCheckerTest : Q := ((pad + topPoint) + ((2 * scalar) * topCheckerHi))
theorem topCheckerTestPrice :
    (topCheckerTest : Q) < (cap : Q) ∧
    ((cap - topCheckerTest) : Q) = ((85802224714232695186839247 / 80704505322479288320000000000) : Q) := by decide +kernel

def topAuditHi : Q := (34594463415205556779194858637 / 79228162514264337593543950336)
theorem topAuditBracket :
    ((topAuditHi - (1 / 79228162514264337593543950336)) : Q) ≥ (0 : Q) ∧
    (((topAuditHi - (1 / 79228162514264337593543950336)) ^ 2) : Q) ≤ (topRad : Q) ∧
    (topRad : Q) < ((topAuditHi ^ 2) : Q) := by decide +kernel

def topAuditTest : Q := ((pad + topPoint) + ((2 * scalar) * topAuditHi))
theorem topAuditTestPrice :
    (topAuditTest : Q) < (cap : Q) ∧
    ((cap - topAuditTest) : Q) = ((147407099628668953043807634660294217 / 138649284399962590788701913088000000000) : Q) := by decide +kernel

def s : Q := 255358431
def lastMass : Q := (((2 / 3) - (((3 * unit) * (delta ^ 2)) * (squares s))) / (t ^ 2))
def mu : Q := (((3 * lastMass) * (t ^ 2)) / 4)
def rootHi : Q := (547948635 / (2 ^ 30))
theorem privateGuards :
    (0 : Q) < ((3 * unit) : Q) ∧
    ((3 * unit) : Q) < (lastMass : Q) ∧
    (0 : Q) < (mu : Q) ∧
    (mu : Q) < ((1 / 2) : Q) ∧
    (0 : Q) < ((rootHi - (1 / (2 ^ 30))) : Q) ∧
    (((rootHi - (1 / (2 ^ 30))) ^ 3) : Q) < (mu : Q) ∧
    (mu : Q) < ((rootHi ^ 3) : Q) ∧
    ((timer - inner) : Q) = ((1 / (10 ^ 6)) : Q) ∧
    (((timer - inner) * rootHi) : Q) > ((5 / (10 ^ 7)) : Q) ∧
    (trim : Q) > (((s / m) ^ 2) : Q) ∧
    ((z / (m ^ 2)) : Q) > ((1 / (2 ^ 59)) : Q) ∧
    (((3 * unit) / k) : Q) > ((1 / (2 ^ 29)) : Q) ∧
    (((z * lastMass) / k) : Q) < (1 : Q) ∧
    ((((lastMass * 3) * (t ^ 2)) / 2) : Q) ≤ (1 : Q) ∧
    (((6 / ((24 * m) + 1)) + (3 / ((12 * m) + 1))) : Q) < ((1 - trim) : Q) ∧
    (((((2 ^ 36) / 4) - 29) - 3) : Q) > ((24 * m) : Q) := by decide +kernel

def draws : Q := ((offset + (lastMass / 3)) + (s * unit))
theorem drawsPrice :
    (draws : Q) < (cap : Q) ∧
    ((cap - draws) : Q) = ((497229569694711956757985066977966221397300869 / 18966103951567254129857827175354125516800000000000000) : Q) := by decide +kernel

def harvestOne : Q := (draws + unit)
theorem harvestOnePrice :
    (harvestOne : Q) < (cap : Q) ∧
    ((cap - harvestOne) : Q) = ((10587056258897190854149619544386054121158193917 / 474152598789181353246445679383853137920000000000000000) : Q) := by decide +kernel

def timerOne : Q := ((offset + (lastMass / 3)) + (timer * rootHi))
theorem timerOnePrice :
    (timerOne : Q) < (cap : Q) ∧
    ((cap - timerOne) : Q) = ((12089182622241688312474031493897460872063070973 / 474152598789181353246445679383853137920000000000000000) : Q) := by decide +kernel

theorem runner :
    (timerOne : Q) < (harvestOne : Q) ∧
    (harvestOne : Q) < ((cap - (2 / (10 ^ 8))) : Q) ∧
    ((inner - cap) : Q) = ((1 / (10 ^ 5)) : Q) ∧
    ((cap - (382107 / 200000)) : Q) = ((7033 / 200000) : Q) ∧
    (((49 / 64) / ((49 / 64) + (1 / 8))) : Q) = ((49 / 57) : Q) ∧
    (((49 / 57) * (((1 / 2) - (1 / 16)) - (1 / (2 ^ 512)))) : Q) > ((1 / 4) : Q) := by decide +kernel

theorem oldMaximum :
    (nearRaw : Q) < (harvestOne : Q) ∧
    (farRaw : Q) < (harvestOne : Q) ∧
    (topRaw : Q) < (harvestOne : Q) ∧
    (nearTest : Q) < (harvestOne : Q) ∧
    (trialDivision : Q) < (harvestOne : Q) ∧
    (assembly : Q) < (harvestOne : Q) ∧
    (dependence : Q) < (harvestOne : Q) ∧
    (products : Q) < (harvestOne : Q) ∧
    (shortProbes : Q) < (harvestOne : Q) ∧
    (retainedSigns : Q) < (harvestOne : Q) ∧
    (expandedSigns : Q) < (harvestOne : Q) ∧
    (admissions : Q) < (harvestOne : Q) ∧
    (splitBatch : Q) < (harvestOne : Q) ∧
    (farLedgerTest : Q) < (harvestOne : Q) ∧
    (farCheckerTest : Q) < (harvestOne : Q) ∧
    (farAuditTest : Q) < (harvestOne : Q) ∧
    (topLedgerTest : Q) < (harvestOne : Q) ∧
    (topCheckerTest : Q) < (harvestOne : Q) ∧
    (topAuditTest : Q) < (harvestOne : Q) ∧
    (draws : Q) < (harvestOne : Q) ∧
    (timerOne : Q) < (harvestOne : Q) := by decide +kernel

def n : Q := ((2 ^ 800) + 37)
def mb : Q := 801
def dOld : Q := 20547787446981381455286405286824700975162964542246114510716479392390852405095889
theorem dOldOdd :
    (dOld : Q) = (((2 * 10273893723490690727643202643412350487581482271123057255358239696195426202547944) + 1) : Q) ∧
    ((((dOld - 2) ^ 3) * mb) : Q) < (((k ^ 3) * n) : Q) ∧
    (((k ^ 3) * n) : Q) ≤ (((dOld ^ 3) * mb) : Q) := by decide +kernel

def da : Q := 29058959050934719003308803320636667875491793217034920292225380756405935921250441
theorem daOdd :
    (da : Q) = (((2 * 14529479525467359501654401660318333937745896608517460146112690378202967960625220) + 1) : Q) ∧
    ((((da - 2) ^ 3) * mb) : Q) < (((ka ^ 3) * n) : Q) ∧
    (((ka ^ 3) * n) : Q) ≤ (((da ^ 3) * mb) : Q) := by decide +kernel

def eb : Q := (up (((b * dOld) * mb) / k))
def loM : Q := (((n - 1) / da) - 1)
def hiM : Q := (n / da)
def sqrtDa : Q := 5390636238045998870765084578178228478974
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
def parent01 : Q := (100000008785959 / 100000000000000)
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
    ((cap - recognition01) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w01 : Q := 15793064931560813344150738943072336846385144559070506171479357999851081503558348305
theorem wRounded01 :
    (w01 : Q) = ((up (g01 * eb)) : Q) := by decide +kernel

def wc01 : Q := 13706860514736783569271590938019549823765328236330663044075501165647853942361851720
theorem wcRounded01 :
    (wc01 : Q) = ((up (parent00 * eb)) : Q) := by decide +kernel

def wp01 : Q := 13706861719015928581234353252958128285878387736924658103510660646273315400704383476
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
def parent02 : Q := (12500004894443 / 12500000000000)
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
    ((cap - recognition02) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w02 : Q := 15793067012919127939617419668491569449438428057008180747477537977820212498762471244
theorem wRounded02 :
    (w02 : Q) = ((up (g02 * eb)) : Q) := by decide +kernel

def wc02 : Q := 13706861719015928581234353252958128285878387736924658103510660646273315400704383476
theorem wcRounded02 :
    (wc02 : Q) = ((up (parent01 * eb)) : Q) := by decide +kernel

def wp02 : Q := 13706865881732583435659365588927819060022888082686217364952254880370106078120187178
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
def parent03 : Q := (50000072065593 / 50000000000000)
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
    ((cap - recognition03) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w03 : Q := 15793074207351545682946972533293356616120853130892037107166410494324290327373577207
theorem wRounded03 :
    (w03 : Q) = ((up (g03 * eb)) : Q) := by decide +kernel

def wc03 : Q := 13706865881732583435659365588927819060022888082686217364952254880370106078120187178
theorem wcRounded03 :
    (wc03 : Q) = ((up (parent02 * eb)) : Q) := by decide +kernel

def wp03 : Q := 13706880270597406825102527582295129859867401090208106860343028255370419434438322394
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
def parent04 : Q := (20000101398091 / 20000000000000)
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
    ((cap - recognition04) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w04 : Q := 15793099075658500757183615199154836467421046473930977375666039734439727060421355663
theorem wRounded04 :
    (w04 : Q) = ((up (g04 * eb)) : Q) := by decide +kernel

def wc04 : Q := 13706880270597406825102527582295129859867401090208106860343028255370419434438322394
theorem wcRounded04 :
    (wc04 : Q) = ((up (parent03 * eb)) : Q) := by decide +kernel

def wp04 : Q := 13706930007211273448632661153298632227848968695866420660379372840881757190720251836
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
def parent05 : Q := (25000440312853 / 25000000000000)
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
    ((cap - recognition05) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w05 : Q := 15793185035558445792560001758893216863332479490113684830433872379267113289404504272
theorem wRounded05 :
    (w05 : Q) = ((up (g05 * eb)) : Q) := by decide +kernel

def wc05 : Q := 13706930007211273448632661153298632227848968695866420660379372840881757190720251836
theorem wcRounded05 :
    (wc05 : Q) = ((up (parent04 * eb)) : Q) := by decide +kernel

def wp05 : Q := 13707101927011140241340288117913060557131435346685791852575353907594479991648359266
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
def parent06 : Q := (50003048367697 / 50000000000000)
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
    ((cap - recognition06) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w06 : Q := 15793482164929471131638732752035901789498477091014763477175389090852172871754666343
theorem wRounded06 :
    (w06 : Q) = ((up (g06 * eb)) : Q) := by decide +kernel

def wc06 : Q := 13707101927011140241340288117913060557131435346685791852575353907594479991648359266
theorem wcRounded06 :
    (wc06 : Q) = ((up (parent05 * eb)) : Q) := by decide +kernel

def wp06 : Q := 13707696185753191737341395895612254958262073201720747691576184194547502877642557120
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
def parent07 : Q := (50010541394269 / 50000000000000)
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
    ((cap - recognition07) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w07 : Q := 15794509223630033149126419612767119095392449258847342546660115304379952840588327149
theorem wRounded07 :
    (w07 : Q) = ((up (g07 * eb)) : Q) := by decide +kernel

def wc07 : Q := 13707696185753191737341395895612254958262073201720747691576184194547502877642557120
theorem wcRounded07 :
    (wc07 : Q) = ((up (parent06 * eb)) : Q) := by decide +kernel

def wp07 : Q := 13709750303154304143678803196283920856099772232152090242655536917295671204506254966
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
def parent08 : Q := (25018220911561 / 25000000000000)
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
    ((cap - recognition08) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w08 : Q := 15798059359285598345201069222797335381851692215957157842451046848921224388360800161
theorem wRounded08 :
    (w08 : Q) = ((up (g08 * eb)) : Q) := by decide +kernel

def wc08 : Q := 13709750303154304143678803196283920856099772232152090242655536917295671204506254966
theorem wcRounded08 :
    (wc08 : Q) = ((up (parent07 * eb)) : Q) := by decide +kernel

def wp08 : Q := 13716850574465502844095962761046406753758442683603155728814644795717694820679980540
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
def parent09 : Q := (12531492340067 / 12500000000000)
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
    ((cap - recognition09) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w09 : Q := 15810330773924519350008958899328408026183359680763807613478199804810222167993140679
theorem wRounded09 :
    (w09 : Q) = ((up (g09 * eb)) : Q) := by decide +kernel

def wc09 : Q := 13716850574465502844095962761046406753758442683603155728814644795717694820679980540
theorem wcRounded09 :
    (wc09 : Q) = ((up (parent08 * eb)) : Q) := by decide +kernel

def wp09 : Q := 13741393403743265605524173257483727998368869647148455250862990373034416911539580205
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
def parent10 : Q := (12608857660473 / 12500000000000)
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
    ((cap - recognition10) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w10 : Q := 15852748200143804369941751732204885748674752796523850549453204018883339166846483486
theorem wRounded10 :
    (w10 : Q) = ((up (g10 * eb)) : Q) := by decide +kernel

def wc10 : Q := 13741393403743265605524173257483727998368869647148455250862990373034416911539580205
theorem wcRounded10 :
    (wc10 : Q) = ((up (parent09 * eb)) : Q) := by decide +kernel

def wp10 : Q := 13826228256181902513171419091799987883105468483337053701756376328853246727604949398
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
def parent11 : Q := (103010231758549 / 100000000000000)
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
    ((cap - recognition11) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w11 : Q := 15999368463578560144267053603919980124773442353926784625873336128164178153343492907
theorem wRounded11 :
    (w11 : Q) = ((up (g11 * eb)) : Q) := by decide +kernel

def wc11 : Q := 13826228256181902513171419091799987883105468483337053701756376328853246727604949398
theorem wcRounded11 :
    (wc11 : Q) = ((up (parent10 * eb)) : Q) := by decide +kernel

def wp11 : Q := 14119468783051403162607435239502965443058672506826101608937686779345820329579689914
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
def parent12 : Q := (2208103784437 / 2000000000000)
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
    ((cap - recognition12) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w12 : Q := 16506176715887976086415233309545473718575277197767512006501135977562260288876987912
theorem wRounded12 :
    (w12 : Q) = ((up (g12 * eb)) : Q) := by decide +kernel

def wc12 : Q := 14119468783051403162607435239502965443058672506826101608937686779345820329579689914
theorem wcRounded12 :
    (wc12 : Q) = ((up (parent11 * eb)) : Q) := by decide +kernel

def wp12 : Q := 15133085287670188804118800246856381335873648839814615891064286327912215555498317427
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
def parent13 : Q := (133203459287033 / 100000000000000)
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
    ((cap - recognition13) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w13 : Q := 18258012366648620087746392796954876947568634438570425193524871855798202211046716578
theorem wRounded13 :
    (w13 : Q) = ((up (g13 * eb)) : Q) := by decide +kernel

def wc13 : Q := 15133085287670188804118800246856381335873648839814615891064286327912215555498317427
theorem wcRounded13 :
    (wc13 : Q) = ((up (parent12 * eb)) : Q) := by decide +kernel

def wp13 : Q := 18258012365277813400877852216159912078609475699144472448930254179529494471287857394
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
def parent14 : Q := (172605759953869 / 100000000000000)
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
    ((cap - recognition14) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w14 : Q := 23658830758649034519848592246986707669785452173140073591444054459040260837263050044
theorem wRounded14 :
    (w14 : Q) = ((up (g14 * eb)) : Q) := by decide +kernel

def wc14 : Q := 18258012365277813400877852216159912078609475699144472448930254179529494471287857394
theorem wcRounded14 :
    (wc14 : Q) = ((up (parent13 * eb)) : Q) := by decide +kernel

def wp14 : Q := 23658830757278225455243130374319095306271006889611953491563955591912867778178624610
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
def parent15 : Q := (240704843498403 / 100000000000000)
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
    ((cap - recognition15) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w15 : Q := 32993077151912377754836350070237527049259045094479294529136371875272382436008343437
theorem wRounded15 :
    (w15 : Q) = ((up (g15 * eb)) : Q) := by decide +kernel

def wc15 : Q := 23658830757278225455243130374319095306271006889611953491563955591912867778178624610
theorem wcRounded15 :
    (wc15 : Q) = ((up (parent14 * eb)) : Q) := by decide +kernel

def wp15 : Q := 32993077150541570764928550623718872095418686927835500330820070413799456839455279159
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
def parent16 : Q := (358400640472733 / 100000000000000)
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
    ((cap - recognition16) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w16 : Q := 49125475874891527258536820110328434372252426318548731178423632487256085176630747017
theorem wRounded16 :
    (w16 : Q) = ((up (g16 * eb)) : Q) := by decide +kernel

def wc16 : Q := 32993077150541570764928550623718872095418686927835500330820070413799456839455279159
theorem wcRounded16 :
    (wc16 : Q) = ((up (parent15 * eb)) : Q) := by decide +kernel

def wp16 : Q := 49125475873520779544814864330568739882521766965490357997663111589038807601092177058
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
def parent17 : Q := (561814547157157 / 100000000000000)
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
    ((cap - recognition17) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w17 : Q := 77007136331702413314260176552820737049038915383448383311638759718539942161886960179
theorem wRounded17 :
    (w17 : Q) = ((up (g17 * eb)) : Q) := by decide +kernel

def wc17 : Q := 49125475873520779544814864330568739882521766965490357997663111589038807601092177058
theorem wcRounded17 :
    (wc17 : Q) = ((up (parent16 * eb)) : Q) := by decide +kernel

def wp17 : Q := 77007136330331619631218506782087738784289861090539080899539367331941945608399076162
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
def parent18 : Q := (913375252775593 / 100000000000000)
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
    ((cap - recognition18) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w18 : Q := 125195071875445819188098209154625952481702895016730666853163671593999602561685457197
theorem wRounded18 :
    (w18 : Q) = ((up (g18 * eb)) : Q) := by decide +kernel

def wc18 : Q := 77007136330331619631218506782087738784289861090539080899539367331941945608399076162
theorem wcRounded18 :
    (wc18 : Q) = ((up (parent17 * eb)) : Q) := by decide +kernel

def wp18 : Q := 125195071874075044734591450082965837315996089731848571360099559265435525134322657727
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
def parent19 : Q := (190122299904299 / 12500000000000)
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
    ((cap - recognition19) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w19 : Q := 208478387643705262092964977710636032432360722506402435176445594784600267847675502886
theorem wRounded19 :
    (w19 : Q) = ((up (g19 * eb)) : Q) := by decide +kernel

def wc19 : Q := 125195071874075044734591450082965837315996089731848571360099559265435525134322657727
theorem wcRounded19 :
    (wc19 : Q) = ((up (parent18 * eb)) : Q) := by decide +kernel

def wp19 : Q := 208478387642334474293703941554605898647955994148957083273564389702766515562578992891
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
def parent20 : Q := (1285550131750097 / 50000000000000)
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
    ((cap - recognition20) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w20 : Q := 352417126813372271229364066933413257179030387024512640038849533120675407208247587393
theorem wRounded20 :
    (w20 : Q) = ((up (g20 * eb)) : Q) := by decide +kernel

def wc20 : Q := 208478387642334474293703941554605898647955994148957083273564389702766515562578992891
theorem wcRounded20 :
    (wc20 : Q) = ((up (parent19 * eb)) : Q) := by decide +kernel

def wp20 : Q := 352417126812001489990365168998187154086763897832595684994300813095223050666422064534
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
def parent21 : Q := (2193014104111093 / 50000000000000)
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
    ((cap - recognition21) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w21 : Q := 601186768639394800978179688699090261706655831195364273673461519246452693398383075193
theorem wRounded21 :
    (w21 : Q) = ((up (g21 * eb)) : Q) := by decide +kernel

def wc21 : Q := 352417126812001489990365168998187154086763897832595684994300813095223050666422064534
theorem wcRounded21 :
    (wc21 : Q) = ((up (parent20 * eb)) : Q) := by decide +kernel

def wp21 : Q := 601186768638024049403434268613131028866509701140683017461756600933793272878537218631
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
def parent22 : Q := (7522772196345683 / 100000000000000)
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
    ((cap - recognition22) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w22 : Q := 1031135891795874314124200485759106606709734584262343127783483152419478697905254032330
theorem wRounded22 :
    (w22 : Q) = ((up (g22 * eb)) : Q) := by decide +kernel

def wc22 : Q := 601186768638024049403434268613131028866509701140683017461756600933793272878537218631
theorem wcRounded22 :
    (wc22 : Q) = ((up (parent21 * eb)) : Q) := by decide +kernel

def wp22 : Q := 1031135891794503523567017198357955400888859233268106989709353952867664174341133717847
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
def parent23 : Q := (6472006890486459 / 50000000000000)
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
    ((cap - recognition23) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w23 : Q := 1774217913967635446926820052424139766598665875937743337270227706011355264052637912284
theorem wRounded23 :
    (w23 : Q) = ((up (g23 * eb)) : Q) := by decide +kernel

def wc23 : Q := 1031135891794503523567017198357955400888859233268106989709353952867664174341133717847
theorem wcRounded23 :
    (wc23 : Q) = ((up (parent22 * eb)) : Q) := by decide +kernel

def wp23 : Q := 1774217913966264709118057396608967565404510845527253146960843904760677325004389131719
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
def parent24 : Q := (22313557623304019 / 100000000000000)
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
    ((cap - recognition24) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w24 : Q := 3058488219303068823054614590630595016188214020417644716154144495884609323595143235864
theorem wRounded24 :
    (w24 : Q) = ((up (g24 * eb)) : Q) := by decide +kernel

def wc24 : Q := 1774217913966264709118057396608967565404510845527253146960843904760677325004389131719
theorem wcRounded24 :
    (wc24 : Q) = ((up (parent23 * eb)) : Q) := by decide +kernel

def wp24 : Q := 3058488219301698068774510187363302262984929119487445232408562958702838468580579939790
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
def parent25 : Q := (38506961005714063 / 100000000000000)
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
    ((cap - recognition25) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w25 : Q := 5278095433518681868691170085273714857304031394906052227526047772507126191572351981571
theorem wRounded25 :
    (w25 : Q) = ((up (g25 * eb)) : Q) := by decide +kernel

def wc25 : Q := 3058488219301698068774510187363302262984929119487445232408562958702838468580579939790
theorem wcRounded25 :
    (wc25 : Q) = ((up (parent24 * eb)) : Q) := by decide +kernel

def wp25 : Q := 5278095433517311146808003603904549570313611704732176077004289019066756419093093453113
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
def parent26 : Q := (4155878496911547 / 6250000000000)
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
    ((cap - recognition26) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w26 : Q := 9114247499739056741630743506255249315675074909914807981965025988665456300388907071544
theorem wRounded26 :
    (w26 : Q) = ((up (g26 * eb)) : Q) := by decide +kernel

def wc26 : Q := 5278095433517311146808003603904549570313611704732176077004289019066756419093093453113
theorem wcRounded26 :
    (wc26 : Q) = ((up (parent25 * eb)) : Q) := by decide +kernel

def wp26 : Q := 9114247499737686002778992322438836295194531832152323543702045184092278554984519573038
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
def parent27 : Q := (114864214153648811 / 100000000000000)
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
    ((cap - recognition27) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w27 : Q := 15744277615390559637902812969115183792465104317849510598099875147054516499969438663696
theorem wRounded27 :
    (w27 : Q) = ((up (g27 * eb)) : Q) := by decide +kernel

def wc27 : Q := 9114247499737686002778992322438836295194531832152323543702045184092278554984519573038
theorem wcRounded27 :
    (wc27 : Q) = ((up (parent26 * eb)) : Q) := by decide +kernel

def wp27 : Q := 15744277615389188822046506190080543908457214734949300811935131776120658922071022043480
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
def parent28 : Q := (39692493149551057 / 20000000000000)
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
    ((cap - recognition28) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w28 : Q := 27202973354153453594678446691581807237242751645109125319915683505402155384397591794055
theorem wRounded28 :
    (w28 : Q) = ((up (g28 * eb)) : Q) := by decide +kernel

def wc28 : Q := 15744277615389188822046506190080543908457214734949300811935131776120658922071022043480
theorem wcRounded28 :
    (wc28 : Q) = ((up (parent27 * eb)) : Q) := by decide +kernel

def wp28 : Q := 27202973354152082839813884898550178004770084373576287312876099062064903509979442486249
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
def parent29 : Q := (85736377300755993 / 25000000000000)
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
    ((cap - recognition29) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w29 : Q := 47007062588013665832445081518541506709300449569108401043766336760250896672864793072043
theorem wRounded29 :
    (w29 : Q) = ((up (g29 * eb)) : Q) := by decide +kernel

def wc29 : Q := 27202973354152082839813884898550178004770084373576287312876099062064903509979442486249
theorem wcRounded29 :
    (wc29 : Q) = ((up (parent28 * eb)) : Q) := by decide +kernel

def wp29 : Q := 47007062588012295075385088482167575052579956074332284643815680982850158995613991609521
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
def parent30 : Q := (592655873331844273 / 100000000000000)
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
    ((cap - recognition30) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w30 : Q := 81234513889992380631675201994100722389986346238581682687548947869546126172918896513063
theorem wRounded30 :
    (w30 : Q) = ((up (g30 * eb)) : Q) := by decide +kernel

def wc30 : Q := 47007062588012295075385088482167575052579956074332284643815680982850158995613991609521
theorem wcRounded30 :
    (wc30 : Q) = ((up (parent29 * eb)) : Q) := by decide +kernel

def wp30 : Q := 81234513889991009940839444313741414262511223240887828942469246867087481302120195785265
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
def parent31 : Q := (1024230848928568463 / 100000000000000)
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
    ((cap - recognition31) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w31 : Q := 140389893811544678129177402001228971773893048679024292914133924717467936486040847385137
theorem wRounded31 :
    (w31 : Q) = ((up (g31 * eb)) : Q) := by decide +kernel

def wc31 : Q := 81234513889991009940839444313741414262511223240887828942469246867087481302120195785265
theorem wcRounded31 :
    (wc31 : Q) = ((up (parent30 * eb)) : Q) := by decide +kernel

def wp31 : Q := 140389893811543307326720322972390541834549543363009911311357764775245792861057586445333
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
def parent32 : Q := (885061417737569137 / 50000000000000)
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
    ((cap - recognition32) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w32 : Q := 242628267998082257262445702012991638744541207471802836002700993565484959103075547055623
theorem wRounded32 :
    (w32 : Q) = ((up (g32 * eb)) : Q) := by decide +kernel

def wc32 : Q := 140389893811543307326720322972390541834549543363009911311357764775245792861057586445333
theorem wcRounded32 :
    (wc32 : Q) = ((up (parent31 * eb)) : Q) := by decide +kernel

def wp32 : Q := 242628267998080886573512343455827379749918830739200455042622714094200033816503969764340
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
def parent33 : Q := (3059249608465474773 / 100000000000000)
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
    ((cap - recognition33) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w33 : Q := 419327076629995182159412969585009342919089897054591715859633590420490716792829738994006
theorem wRounded33 :
    (w33 : Q) = ((up (g33 * eb)) : Q) := by decide +kernel

def wc33 : Q := 242628267998080886573512343455827379749918830739200455042622714094200033816503969764340
theorem wcRounded33 :
    (wc33 : Q) = ((up (parent32 * eb)) : Q) := by decide +kernel

def wp33 : Q := 419327076629993811441147229093294836619140565147652684420445693967922731391529196803222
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
def parent34 : Q := (2643625133244665311 / 50000000000000)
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
    ((cap - recognition34) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w34 : Q := 724716019092742795072030634604053217335425291810377063001894295705508150268798378608327
theorem wRounded34 :
    (w34 : Q) = ((up (g34 * eb)) : Q) := by decide +kernel

def wc34 : Q := 419327076629993811441147229093294836619140565147652684420445693967922731391529196803222
theorem wcRounded34 :
    (wc34 : Q) = ((up (parent33 * eb)) : Q) := by decide +kernel

def wp34 : Q := 724716019092741424279590390835181019995341546025396874916624096071848042194300385774037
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
def parent35 : Q := (9137908740240496367 / 100000000000000)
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
    ((cap - recognition35) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w35 : Q := 1252520404988707406122593688311152758787546795754157680345295716195500447713813660406212
theorem wRounded35 :
    (w35 : Q) = ((up (g35 * eb)) : Q) := by decide +kernel

def wc35 : Q := 724716019092741424279590390835181019995341546025396874916624096071848042194300385774037
theorem wcRounded35 :
    (wc35 : Q) = ((up (parent34 * eb)) : Q) := by decide +kernel

def wp35 : Q := 1252520404988706035339052126759087530823544765073258030618525691942550312061943951492567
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
def parent36 : Q := (3158602062433741983 / 20000000000000)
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
    ((cap - recognition36) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w36 : Q := 2164725894566962712176215092343415104886294307961465799294085827733799789223369376532130
theorem wRounded36 :
    (w36 : Q) = ((up (g36 * eb)) : Q) := by decide +kernel

def wc36 : Q := 1252520404988706035339052126759087530823544765073258030618525691942550312061943951492567
theorem wcRounded36 :
    (wc36 : Q) = ((up (parent35 * eb)) : Q) := by decide +kernel

def wp36 : Q := 2164725894566961341475765010161337099433916600235406480035801464897041965276294282079233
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
def parent37 : Q := (852969909511388361 / 3125000000000)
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
    ((cap - recognition37) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w37 : Q := 3741292663340883410215421884335287469199142883425963508202763841750776312896131802408822
theorem wRounded37 :
    (w37 : Q) = ((up (g37 * eb)) : Q) := by decide +kernel

def wc37 : Q := 2164725894566961341475765010161337099433916600235406480035801464897041965276294282079233
theorem wcRounded37 :
    (wc37 : Q) = ((up (parent36 * eb)) : Q) := by decide +kernel

def wp37 : Q := 3741292663340882039398766148668572450257391434698011585926048526894427265477096139978147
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
def parent38 : Q := (47174015493879404531 / 100000000000000)
def debit38 : Q := parent38
def pt38 : Q := ((((ka * g38) / 3) + ra) / parent37)
theorem parentStep38 :
    (parent38 : Q) = ((min v ((down (grid * (min (g38 - xi) ((2 * g38) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent37 : Q) < (parent38 : Q) ∧
    (parent38 : Q) < (v : Q) := by decide +kernel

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
    ((cap - recognition38) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w38 : Q := 6466076502946369952382305358125252943182833628778931324498187967353614235987806785759793
theorem wRounded38 :
    (w38 : Q) = ((up (g38 * eb)) : Q) := by decide +kernel

def wc38 : Q := 3741292663340882039398766148668572450257391434698011585926048526894427265477096139978147
theorem wcRounded38 :
    (wc38 : Q) = ((up (parent37 * eb)) : Q) := by decide +kernel

def wp38 : Q := 6466076502946368581562503893780764355636639460984925450439116577452056696903456263587880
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
def parent39 : Q := (16306179577901008299 / 20000000000000)
def debit39 : Q := parent39
def pt39 : Q := ((((ka * g39) / 3) + ra) / parent38)
theorem parentStep39 :
    (parent39 : Q) = ((min v ((down (grid * (min (g39 - xi) ((2 * g39) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent38 : Q) < (parent39 : Q) ∧
    (parent39 : Q) < (v : Q) := by decide +kernel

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
    ((cap - recognition39) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w39 : Q := 11175326450126933513010926184402292747600929825799311348382753499675962388554859159966655
theorem wRounded39 :
    (w39 : Q) = ((up (g39 * eb)) : Q) := by decide +kernel

def wc39 : Q := 6466076502946368581562503893780764355636639460984925450439116577452056696903456263587880
theorem wcRounded39 :
    (wc39 : Q) = ((up (parent38 * eb)) : Q) := by decide +kernel

def wp39 : Q := 11175326450126932142246941735815660049155247677170651765878277433210567963082632588708711
theorem wpRounded39 :
    (wp39 : Q) = ((up (parent39 * eb)) : Q) := by decide +kernel

def charge39 : Q := wp39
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

def g40 : Q := ((3 * (((j - ra) * parent39) - ra)) / ka)
def parent40 : Q := (140909973856982413757 / 100000000000000)
def debit40 : Q := parent40
def pt40 : Q := ((((ka * g40) / 3) + ra) / parent39)
theorem parentStep40 :
    (parent40 : Q) = ((min v ((down (grid * (min (g40 - xi) ((2 * g40) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent39 : Q) < (parent40 : Q) ∧
    (parent40 : Q) < (v : Q) := by decide +kernel

def area40 : Q := (((((2 * g40) - debit40) * b) - j) - (2 * xi))
theorem guards40 :
    (parent40 : Q) < (g40 : Q) ∧
    (parent40 : Q) < ((2 * parent39) : Q) ∧
    (g40 : Q) < ((2 * parent39) : Q) ∧
    (area40 : Q) > (xi : Q) ∧
    ((((2 * g40) - debit40) * b) : Q) > (ra : Q) ∧
    (((g40 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g40 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt40 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent39) * b) : Q) > ((2 * pt40) : Q) ∧
    (pt40 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw40 : Q := ((pad + pt40) + ra)
theorem raw40Price :
    (raw40 : Q) = (cap : Q) ∧
    ((cap - raw40) : Q) = (0 : Q) := by decide +kernel

def recognition40 : Q := (pad + pt40)
theorem recognition40Price :
    (recognition40 : Q) < (cap : Q) ∧
    ((cap - recognition40) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w40 : Q := 19314333567928648208784478795324613234797628898019570057331893441386767043440007506969160
theorem wRounded40 :
    (w40 : Q) = ((up (g40 * eb)) : Q) := by decide +kernel

def wc40 : Q := 11175326450126932142246941735815660049155247677170651765878277433210567963082632588708711
theorem wcRounded40 :
    (wc40 : Q) = ((up (parent39 * eb)) : Q) := by decide +kernel

def wp40 : Q := 19314333567928646838025477614522452554904487493424263029108160355169678940125170442874517
theorem wpRounded40 :
    (wp40 : Q) = ((up (parent40 * eb)) : Q) := by decide +kernel

def charge40 : Q := wp40
theorem rounded40 :
    (w40 : Q) > (((max wc40 wp40) + 6) : Q) ∧
    (((max w40 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w40)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w40))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w40 - 1))) - (16 * ((charge40 + mb) + da))) : Q) > ((((hiM + (3 * w40)) + charge40) + 8) : Q) ∧
    ((15 * ((loM + (da * (w40 - 1))) - (16 * ((charge40 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w40)) + charge40) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w40))) / ((3 * da) * wc40)) : Q) < ((pt40 + xi) : Q) ∧
    ((((ka * (height + (da * w40))) / ((3 * da) * wc40)) + (ra * (1 + ((w40 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w40) - charge40) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g41 : Q := ((3 * (((j - ra) * parent40) - ra)) / ka)
def parent41 : Q := (243534962415326339317 / 100000000000000)
def debit41 : Q := parent41
def pt41 : Q := ((((ka * g41) / 3) + ra) / parent40)
theorem parentStep41 :
    (parent41 : Q) = ((min v ((down (grid * (min (g41 - xi) ((2 * g41) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent40 : Q) < (parent41 : Q) ∧
    (parent41 : Q) < (v : Q) := by decide +kernel

def area41 : Q := (((((2 * g41) - debit41) * b) - j) - (2 * xi))
theorem guards41 :
    (parent41 : Q) < (g41 : Q) ∧
    (parent41 : Q) < ((2 * parent40) : Q) ∧
    (g41 : Q) < ((2 * parent40) : Q) ∧
    (area41 : Q) > (xi : Q) ∧
    ((((2 * g41) - debit41) * b) : Q) > (ra : Q) ∧
    (((g41 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g41 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt41 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent40) * b) : Q) > ((2 * pt41) : Q) ∧
    (pt41 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw41 : Q := ((pad + pt41) + ra)
theorem raw41Price :
    (raw41 : Q) = (cap : Q) ∧
    ((cap - raw41) : Q) = (0 : Q) := by decide +kernel

def recognition41 : Q := (pad + pt41)
theorem recognition41Price :
    (recognition41 : Q) < (cap : Q) ∧
    ((cap - recognition41) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w41 : Q := 33380997602885433647378370347172632245236768479769206975033527555298426107963954275374339
theorem wRounded41 :
    (w41 : Q) = ((up (g41 * eb)) : Q) := by decide +kernel

def wc41 : Q := 19314333567928646838025477614522452554904487493424263029108160355169678940125170442874517
theorem wcRounded41 :
    (wc41 : Q) = ((up (parent40 * eb)) : Q) := by decide +kernel

def wp41 : Q := 33380997602885432276591399184026185740401257750370613095358816279622995389253333594780693
theorem wpRounded41 :
    (wp41 : Q) = ((up (parent41 * eb)) : Q) := by decide +kernel

def charge41 : Q := wp41
theorem rounded41 :
    (w41 : Q) > (((max wc41 wp41) + 6) : Q) ∧
    (((max w41 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w41)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w41))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w41 - 1))) - (16 * ((charge41 + mb) + da))) : Q) > ((((hiM + (3 * w41)) + charge41) + 8) : Q) ∧
    ((15 * ((loM + (da * (w41 - 1))) - (16 * ((charge41 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w41)) + charge41) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w41))) / ((3 * da) * wc41)) : Q) < ((pt41 + xi) : Q) ∧
    ((((ka * (height + (da * w41))) / ((3 * da) * wc41)) + (ra * (1 + ((w41 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w41) - charge41) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g42 : Q := ((3 * (((j - ra) * parent41) - ra)) / ka)
def parent42 : Q := (420901957522637581203 / 100000000000000)
def debit42 : Q := parent42
def pt42 : Q := ((((ka * g42) / 3) + ra) / parent41)
theorem parentStep42 :
    (parent42 : Q) = ((min v ((down (grid * (min (g42 - xi) ((2 * g42) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent41 : Q) < (parent42 : Q) ∧
    (parent42 : Q) < (v : Q) := by decide +kernel

def area42 : Q := (((((2 * g42) - debit42) * b) - j) - (2 * xi))
theorem guards42 :
    (parent42 : Q) < (g42 : Q) ∧
    (parent42 : Q) < ((2 * parent41) : Q) ∧
    (g42 : Q) < ((2 * parent41) : Q) ∧
    (area42 : Q) > (xi : Q) ∧
    ((((2 * g42) - debit42) * b) : Q) > (ra : Q) ∧
    (((g42 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g42 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt42 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent41) * b) : Q) > ((2 * pt42) : Q) ∧
    (pt42 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw42 : Q := ((pad + pt42) + ra)
theorem raw42Price :
    (raw42 : Q) = (cap : Q) ∧
    ((cap - raw42) : Q) = (0 : Q) := by decide +kernel

def recognition42 : Q := (pad + pt42)
theorem recognition42Price :
    (recognition42 : Q) < (cap : Q) ∧
    ((cap - recognition42) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w42 : Q := 57692444221424601065758571067124923712866876863862031411755979219034613596491057187646300
theorem wRounded42 :
    (w42 : Q) = ((up (g42 * eb)) : Q) := by decide +kernel

def wc42 : Q := 33380997602885432276591399184026185740401257750370613095358816279622995389253333594780693
theorem wcRounded42 :
    (wc42 : Q) = ((up (parent41 * eb)) : Q) := by decide +kernel

def wp42 : Q := 57692444221424599695007977911721115095120231744385906496901713778338038057144700099956420
theorem wpRounded42 :
    (wp42 : Q) = ((up (parent42 * eb)) : Q) := by decide +kernel

def charge42 : Q := wp42
theorem rounded42 :
    (w42 : Q) > (((max wc42 wp42) + 6) : Q) ∧
    (((max w42 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w42)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w42))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w42 - 1))) - (16 * ((charge42 + mb) + da))) : Q) > ((((hiM + (3 * w42)) + charge42) + 8) : Q) ∧
    ((15 * ((loM + (da * (w42 - 1))) - (16 * ((charge42 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w42)) + charge42) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w42))) / ((3 * da) * wc42)) : Q) < ((pt42 + xi) : Q) ∧
    ((((ka * (height + (da * w42))) / ((3 * da) * wc42)) + (ra * (1 + ((w42 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w42) - charge42) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g43 : Q := ((3 * (((j - ra) * parent42) - ra)) / ka)
def parent43 : Q := (727445728151289131143 / 100000000000000)
def debit43 : Q := parent43
def pt43 : Q := ((((ka * g43) / 3) + ra) / parent42)
theorem parentStep43 :
    (parent43 : Q) = ((min v ((down (grid * (min (g43 - xi) ((2 * g43) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent42 : Q) < (parent43 : Q) ∧
    (parent43 : Q) < (v : Q) := by decide +kernel

def area43 : Q := (((((2 * g43) - debit43) * b) - j) - (2 * xi))
theorem guards43 :
    (parent43 : Q) < (g43 : Q) ∧
    (parent43 : Q) < ((2 * parent42) : Q) ∧
    (g43 : Q) < ((2 * parent42) : Q) ∧
    (area43 : Q) > (xi : Q) ∧
    ((((2 * g43) - debit43) * b) : Q) > (ra : Q) ∧
    (((g43 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g43 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt43 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent42) * b) : Q) > ((2 * pt43) : Q) ∧
    (pt43 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw43 : Q := ((pad + pt43) + ra)
theorem raw43Price :
    (raw43 : Q) = (cap : Q) ∧
    ((cap - raw43) : Q) = (0 : Q) := by decide +kernel

def recognition43 : Q := (pad + pt43)
theorem recognition43Price :
    (recognition43 : Q) < (cap : Q) ∧
    ((cap - recognition43) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w43 : Q := 99709971278108534069757729111954018173418655259871666590652084259917722914954576264585610
theorem wRounded43 :
    (w43 : Q) = ((up (g43 * eb)) : Q) := by decide +kernel

def wc43 : Q := 57692444221424599695007977911721115095120231744385906496901713778338038057144700099956420
theorem wcRounded43 :
    (wc43 : Q) = ((up (parent42 * eb)) : Q) := by decide +kernel

def wp43 : Q := 99709971278108532699000326331633716461875309580219705084228696107968337877822348055259440
theorem wpRounded43 :
    (wp43 : Q) = ((up (parent43 * eb)) : Q) := by decide +kernel

def charge43 : Q := wp43
theorem rounded43 :
    (w43 : Q) > (((max wc43 wp43) + 6) : Q) ∧
    (((max w43 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w43)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w43))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w43 - 1))) - (16 * ((charge43 + mb) + da))) : Q) > ((((hiM + (3 * w43)) + charge43) + 8) : Q) ∧
    ((15 * ((loM + (da * (w43 - 1))) - (16 * ((charge43 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w43)) + charge43) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w43))) / ((3 * da) * wc43)) : Q) < ((pt43 + xi) : Q) ∧
    ((((ka * (height + (da * w43))) / ((3 * da) * wc43)) + (ra * (1 + ((w43 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w43) - charge43) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g44 : Q := ((3 * (((j - ra) * parent43) - ra)) / ka)
def parent44 : Q := (1257246006125090327269 / 100000000000000)
def debit44 : Q := parent44
def pt44 : Q := ((((ka * g44) / 3) + ra) / parent43)
theorem parentStep44 :
    (parent44 : Q) = ((min v ((down (grid * (min (g44 - xi) ((2 * g44) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent43 : Q) < (parent44 : Q) ∧
    (parent44 : Q) < (v : Q) := by decide +kernel

def area44 : Q := (((((2 * g44) - debit44) * b) - j) - (2 * xi))
theorem guards44 :
    (parent44 : Q) < (g44 : Q) ∧
    (parent44 : Q) < ((2 * parent43) : Q) ∧
    (g44 : Q) < ((2 * parent43) : Q) ∧
    (area44 : Q) > (xi : Q) ∧
    ((((2 * g44) - debit44) * b) : Q) > (ra : Q) ∧
    (((g44 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g44 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt44 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent43) * b) : Q) > ((2 * pt44) : Q) ∧
    (pt44 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw44 : Q := ((pad + pt44) + ra)
theorem raw44Price :
    (raw44 : Q) = (cap : Q) ∧
    ((cap - raw44) : Q) = (0 : Q) := by decide +kernel

def recognition44 : Q := (pad + pt44)
theorem recognition44Price :
    (recognition44 : Q) < (cap : Q) ∧
    ((cap - recognition44) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w44 : Q := 172328956386665210884423333552893111010811981297125468653614791293340379794963053973795672
theorem wRounded44 :
    (w44 : Q) = ((up (g44 * eb)) : Q) := by decide +kernel

def wc44 : Q := 99709971278108532699000326331633716461875309580219705084228696107968337877822348055259440
theorem wcRounded44 :
    (wc44 : Q) = ((up (parent43 * eb)) : Q) := by decide +kernel

def wp44 : Q := 172328956386665209513720900901634778082281229885806063904335350188422769838618733117917863
theorem wpRounded44 :
    (wp44 : Q) = ((up (parent44 * eb)) : Q) := by decide +kernel

def charge44 : Q := wp44
theorem rounded44 :
    (w44 : Q) > (((max wc44 wp44) + 6) : Q) ∧
    (((max w44 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w44)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w44))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w44 - 1))) - (16 * ((charge44 + mb) + da))) : Q) > ((((hiM + (3 * w44)) + charge44) + 8) : Q) ∧
    ((15 * ((loM + (da * (w44 - 1))) - (16 * ((charge44 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w44)) + charge44) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w44))) / ((3 * da) * wc44)) : Q) < ((pt44 + xi) : Q) ∧
    ((((ka * (height + (da * w44))) / ((3 * da) * wc44)) + (ra * (1 + ((w44 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w44) - charge44) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g45 : Q := ((3 * (((j - ra) * parent44) - ra)) / ka)
def parent45 : Q := (1086450500201842898319 / 50000000000000)
def debit45 : Q := parent45
def pt45 : Q := ((((ka * g45) / 3) + ra) / parent44)
theorem parentStep45 :
    (parent45 : Q) = ((min v ((down (grid * (min (g45 - xi) ((2 * g45) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent44 : Q) < (parent45 : Q) ∧
    (parent45 : Q) < (v : Q) := by decide +kernel

def area45 : Q := (((((2 * g45) - debit45) * b) - j) - (2 * xi))
theorem guards45 :
    (parent45 : Q) < (g45 : Q) ∧
    (parent45 : Q) < ((2 * parent44) : Q) ∧
    (g45 : Q) < ((2 * parent44) : Q) ∧
    (area45 : Q) > (xi : Q) ∧
    ((((2 * g45) - debit45) * b) : Q) > (ra : Q) ∧
    (((g45 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g45 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt45 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent44) * b) : Q) > ((2 * pt45) : Q) ∧
    (pt45 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw45 : Q := ((pad + pt45) + ra)
theorem raw45Price :
    (raw45 : Q) = (cap : Q) ∧
    ((cap - raw45) : Q) = (0 : Q) := by decide +kernel

def recognition45 : Q := (pad + pt45)
theorem recognition45Price :
    (recognition45 : Q) < (cap : Q) ∧
    ((cap - recognition45) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w45 : Q := 297836509248653367978311266319460455420753481473611971499818588403212369192588146704731597
theorem wRounded45 :
    (w45 : Q) = ((up (g45 * eb)) : Q) := by decide +kernel

def wc45 : Q := 172328956386665209513720900901634778082281229885806063904335350188422769838618733117917863
theorem wcRounded45 :
    (wc45 : Q) = ((up (parent44 * eb)) : Q) := by decide +kernel

def wp45 : Q := 297836509248653366607512744348568090768055891426759730929813998032717522734856614823371331
theorem wpRounded45 :
    (wp45 : Q) = ((up (parent45 * eb)) : Q) := by decide +kernel

def charge45 : Q := wp45
theorem rounded45 :
    (w45 : Q) > (((max wc45 wp45) + 6) : Q) ∧
    (((max w45 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w45)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w45))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w45 - 1))) - (16 * ((charge45 + mb) + da))) : Q) > ((((hiM + (3 * w45)) + charge45) + 8) : Q) ∧
    ((15 * ((loM + (da * (w45 - 1))) - (16 * ((charge45 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w45)) + charge45) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w45))) / ((3 * da) * wc45)) : Q) < ((pt45 + xi) : Q) ∧
    ((((ka * (height + (da * w45))) / ((3 * da) * wc45)) + (ra * (1 + ((w45 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w45) - charge45) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g46 : Q := ((3 * (((j - ra) * parent45) - ra)) / ka)
def parent46 : Q := (375542955579412871557 / 10000000000000)
def debit46 : Q := parent46
def pt46 : Q := ((((ka * g46) / 3) + ra) / parent45)
theorem parentStep46 :
    (parent46 : Q) = ((min v ((down (grid * (min (g46 - xi) ((2 * g46) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent45 : Q) < (parent46 : Q) ∧
    (parent46 : Q) < (v : Q) := by decide +kernel

def area46 : Q := (((((2 * g46) - debit46) * b) - j) - (2 * xi))
theorem guards46 :
    (parent46 : Q) < (g46 : Q) ∧
    (parent46 : Q) < ((2 * parent45) : Q) ∧
    (g46 : Q) < ((2 * parent45) : Q) ∧
    (area46 : Q) > (xi : Q) ∧
    ((((2 * g46) - debit46) * b) : Q) > (ra : Q) ∧
    (((g46 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g46 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt46 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent45) * b) : Q) > ((2 * pt46) : Q) ∧
    (pt46 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw46 : Q := ((pad + pt46) + ra)
theorem raw46Price :
    (raw46 : Q) = (cap : Q) ∧
    ((cap - raw46) : Q) = (0 : Q) := by decide +kernel

def recognition46 : Q := (pad + pt46)
theorem recognition46Price :
    (recognition46 : Q) < (cap : Q) ∧
    ((cap - recognition46) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w46 : Q := 514751490941900417338162418180393564168396378237059665100909469408490323864051058888830622
theorem wRounded46 :
    (w46 : Q) = ((up (g46 * eb)) : Q) := by decide +kernel

def wc46 : Q := 297836509248653366607512744348568090768055891426759730929813998032717522734856614823371331
theorem wcRounded46 :
    (wc46 : Q) = ((up (parent45 * eb)) : Q) := by decide +kernel

def wp46 : Q := 514751490941900415967459934230075192080632716240885767218841275819090454562489325119903628
theorem wpRounded46 :
    (wp46 : Q) = ((up (parent46 * eb)) : Q) := by decide +kernel

def charge46 : Q := wp46
theorem rounded46 :
    (w46 : Q) > (((max wc46 wp46) + 6) : Q) ∧
    (((max w46 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w46)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w46))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w46 - 1))) - (16 * ((charge46 + mb) + da))) : Q) > ((((hiM + (3 * w46)) + charge46) + 8) : Q) ∧
    ((15 * ((loM + (da * (w46 - 1))) - (16 * ((charge46 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w46)) + charge46) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w46))) / ((3 * da) * wc46)) : Q) < ((pt46 + xi) : Q) ∧
    ((((ka * (height + (da * w46))) / ((3 * da) * wc46)) + (ra * (1 + ((w46 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w46) - charge46) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g47 : Q := ((3 * (((j - ra) * parent46) - ra)) / ka)
def parent47 : Q := (6490517164418233643103 / 100000000000000)
def debit47 : Q := parent47
def pt47 : Q := ((((ka * g47) / 3) + ra) / parent46)
theorem parentStep47 :
    (parent47 : Q) = ((min v ((down (grid * (min (g47 - xi) ((2 * g47) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent46 : Q) < (parent47 : Q) ∧
    (parent47 : Q) < (v : Q) := by decide +kernel

def area47 : Q := (((((2 * g47) - debit47) * b) - j) - (2 * xi))
theorem guards47 :
    (parent47 : Q) < (g47 : Q) ∧
    (parent47 : Q) < ((2 * parent46) : Q) ∧
    (g47 : Q) < ((2 * parent46) : Q) ∧
    (area47 : Q) > (xi : Q) ∧
    ((((2 * g47) - debit47) * b) : Q) > (ra : Q) ∧
    (((g47 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g47 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt47 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent46) * b) : Q) > ((2 * pt47) : Q) ∧
    (pt47 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw47 : Q := ((pad + pt47) + ra)
theorem raw47Price :
    (raw47 : Q) = (cap : Q) ∧
    ((cap - raw47) : Q) = (0 : Q) := by decide +kernel

def recognition47 : Q := (pad + pt47)
theorem recognition47Price :
    (recognition47 : Q) < (cap : Q) ∧
    ((cap - recognition47) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w47 : Q := 889646134411856390441734378798204413241211791799913342235850626721717467259961285648557344
theorem wRounded47 :
    (w47 : Q) = ((up (g47 * eb)) : Q) := by decide +kernel

def wc47 : Q := 514751490941900415967459934230075192080632716240885767218841275819090454562489325119903628
theorem wcRounded47 :
    (wc47 : Q) = ((up (parent46 * eb)) : Q) := by decide +kernel

def wp47 : Q := 889646134411856389070934707720996373407507154206274117042916957934106279057640903169905604
theorem wpRounded47 :
    (wp47 : Q) = ((up (parent47 * eb)) : Q) := by decide +kernel

def charge47 : Q := wp47
theorem rounded47 :
    (w47 : Q) > (((max wc47 wp47) + 6) : Q) ∧
    (((max w47 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w47)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w47))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w47 - 1))) - (16 * ((charge47 + mb) + da))) : Q) > ((((hiM + (3 * w47)) + charge47) + 8) : Q) ∧
    ((15 * ((loM + (da * (w47 - 1))) - (16 * ((charge47 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w47)) + charge47) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w47))) / ((3 * da) * wc47)) : Q) < ((pt47 + xi) : Q) ∧
    ((((ka * (height + (da * w47))) / ((3 * da) * wc47)) + (ra * (1 + ((w47 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w47) - charge47) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g48 : Q := ((3 * (((j - ra) * parent47) - ra)) / ka)
def parent48 : Q := (1402196892302913561069 / 12500000000000)
def debit48 : Q := parent48
def pt48 : Q := ((((ka * g48) / 3) + ra) / parent47)
theorem parentStep48 :
    (parent48 : Q) = ((min v ((down (grid * (min (g48 - xi) ((2 * g48) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent47 : Q) < (parent48 : Q) ∧
    (parent48 : Q) < (v : Q) := by decide +kernel

def area48 : Q := (((((2 * g48) - debit48) * b) - j) - (2 * xi))
theorem guards48 :
    (parent48 : Q) < (g48 : Q) ∧
    (parent48 : Q) < ((2 * parent47) : Q) ∧
    (g48 : Q) < ((2 * parent47) : Q) ∧
    (area48 : Q) > (xi : Q) ∧
    ((((2 * g48) - debit48) * b) : Q) > (ra : Q) ∧
    (((g48 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g48 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt48 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent47) * b) : Q) > ((2 * pt48) : Q) ∧
    (pt48 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw48 : Q := ((pad + pt48) + ra)
theorem raw48Price :
    (raw48 : Q) = (cap : Q) ∧
    ((cap - raw48) : Q) = (0 : Q) := by decide +kernel

def recognition48 : Q := (pad + pt48)
theorem recognition48Price :
    (recognition48 : Q) < (cap : Q) ∧
    ((cap - recognition48) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w48 : Q := 1537577377359474565251086134557812947345877345980301319625057765499374160185204326633516894
theorem wRounded48 :
    (w48 : Q) = ((up (g48 * eb)) : Q) := by decide +kernel

def wc48 : Q := 889646134411856389070934707720996373407507154206274117042916957934106279057640903169905604
theorem wcRounded48 :
    (wc48 : Q) = ((up (parent47 * eb)) : Q) := by decide +kernel

def wp48 : Q := 1537577377359474563880342158508605060125877031183977931755400408983409898034959000901381874
theorem wpRounded48 :
    (wp48 : Q) = ((up (parent48 * eb)) : Q) := by decide +kernel

def charge48 : Q := wp48
theorem rounded48 :
    (w48 : Q) > (((max wc48 wp48) + 6) : Q) ∧
    (((max w48 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w48)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w48))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w48 - 1))) - (16 * ((charge48 + mb) + da))) : Q) > ((((hiM + (3 * w48)) + charge48) + 8) : Q) ∧
    ((15 * ((loM + (da * (w48 - 1))) - (16 * ((charge48 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w48)) + charge48) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w48))) / ((3 * da) * wc48)) : Q) < ((pt48 + xi) : Q) ∧
    ((((ka * (height + (da * w48))) / ((3 * da) * wc48)) + (ra * (1 + ((w48 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w48) - charge48) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g49 : Q := ((3 * (((j - ra) * parent48) - ra)) / ka)
def parent49 : Q := (4846839977110582889493 / 25000000000000)
def debit49 : Q := parent49
def pt49 : Q := ((((ka * g49) / 3) + ra) / parent48)
theorem parentStep49 :
    (parent49 : Q) = ((min v ((down (grid * (min (g49 - xi) ((2 * g49) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent48 : Q) < (parent49 : Q) ∧
    (parent49 : Q) < (v : Q) := by decide +kernel

def area49 : Q := (((((2 * g49) - debit49) * b) - j) - (2 * xi))
theorem guards49 :
    (parent49 : Q) < (g49 : Q) ∧
    (parent49 : Q) < ((2 * parent48) : Q) ∧
    (g49 : Q) < ((2 * parent48) : Q) ∧
    (area49 : Q) > (xi : Q) ∧
    ((((2 * g49) - debit49) * b) : Q) > (ra : Q) ∧
    (((g49 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g49 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt49 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent48) * b) : Q) > ((2 * pt49) : Q) ∧
    (pt49 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw49 : Q := ((pad + pt49) + ra)
theorem raw49Price :
    (raw49 : Q) = (cap : Q) ∧
    ((cap - raw49) : Q) = (0 : Q) := by decide +kernel

def recognition49 : Q := (pad + pt49)
theorem recognition49Price :
    (recognition49 : Q) < (cap : Q) ∧
    ((cap - recognition49) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w49 : Q := 2657398380140191380472391879591443804298089571707595662961175515692042221197140112589942504
theorem wRounded49 :
    (w49 : Q) = ((up (g49 * eb)) : Q) := by decide +kernel

def wc49 : Q := 1537577377359474563880342158508605060125877031183977931755400408983409898034959000901381874
theorem wcRounded49 :
    (wc49 : Q) = ((up (parent48 * eb)) : Q) := by decide +kernel

def wp49 : Q := 2657398380140191379101575942568284069782896546112376414018587134207301509033836241460120620
theorem wpRounded49 :
    (wp49 : Q) = ((up (parent49 * eb)) : Q) := by decide +kernel

def charge49 : Q := wp49
theorem rounded49 :
    (w49 : Q) > (((max wc49 wp49) + 6) : Q) ∧
    (((max w49 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w49)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w49))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w49 - 1))) - (16 * ((charge49 + mb) + da))) : Q) > ((((hiM + (3 * w49)) + charge49) + 8) : Q) ∧
    ((15 * ((loM + (da * (w49 - 1))) - (16 * ((charge49 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w49)) + charge49) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w49))) / ((3 * da) * wc49)) : Q) < ((pt49 + xi) : Q) ∧
    ((((ka * (height + (da * w49))) / ((3 * da) * wc49)) + (ra * (1 + ((w49 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w49) - charge49) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g50 : Q := ((3 * (((j - ra) * parent49) - ra)) / ka)
def parent50 : Q := (33507217027919056971413 / 100000000000000)
def debit50 : Q := parent50
def pt50 : Q := ((((ka * g50) / 3) + ra) / parent49)
theorem parentStep50 :
    (parent50 : Q) = ((min v ((down (grid * (min (g50 - xi) ((2 * g50) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent49 : Q) < (parent50 : Q) ∧
    (parent50 : Q) < (v : Q) := by decide +kernel

def area50 : Q := (((((2 * g50) - debit50) * b) - j) - (2 * xi))
theorem guards50 :
    (parent50 : Q) < (g50 : Q) ∧
    (parent50 : Q) < ((2 * parent49) : Q) ∧
    (g50 : Q) < ((2 * parent49) : Q) ∧
    (area50 : Q) > (xi : Q) ∧
    ((((2 * g50) - debit50) * b) : Q) > (ra : Q) ∧
    (((g50 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g50 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt50 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent49) * b) : Q) > ((2 * pt50) : Q) ∧
    (pt50 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw50 : Q := ((pad + pt50) + ra)
theorem raw50Price :
    (raw50 : Q) = (cap : Q) ∧
    ((cap - raw50) : Q) = (0 : Q) := by decide +kernel

def recognition50 : Q := (pad + pt50)
theorem recognition50Price :
    (recognition50 : Q) < (cap : Q) ∧
    ((cap - recognition50) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w50 : Q := 4592787500386997246848438747129779550804572762680390590315380528984076494004058526446299930
theorem wRounded50 :
    (w50 : Q) = ((up (g50 * eb)) : Q) := by decide +kernel

def wc50 : Q := 2657398380140191379101575942568284069782896546112376414018587134207301509033836241460120620
theorem wcRounded50 :
    (wc50 : Q) = ((up (parent49 * eb)) : Q) := by decide +kernel

def wp50 : Q := 4592787500386997245477653084278311701717009187898380932135641960244683525373265824259632922
theorem wpRounded50 :
    (wp50 : Q) = ((up (parent50 * eb)) : Q) := by decide +kernel

def charge50 : Q := wp50
theorem rounded50 :
    (w50 : Q) > (((max wc50 wp50) + 6) : Q) ∧
    (((max w50 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w50)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w50))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w50 - 1))) - (16 * ((charge50 + mb) + da))) : Q) > ((((hiM + (3 * w50)) + charge50) + 8) : Q) ∧
    ((15 * ((loM + (da * (w50 - 1))) - (16 * ((charge50 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w50)) + charge50) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w50))) / ((3 * da) * wc50)) : Q) < ((pt50 + xi) : Q) ∧
    ((((ka * (height + (da * w50))) / ((3 * da) * wc50)) + (ra * (1 + ((w50 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w50) - charge50) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g51 : Q := ((3 * (((j - ra) * parent50) - ra)) / ka)
def parent51 : Q := (57910597372291745067139 / 100000000000000)
def debit51 : Q := parent51
def pt51 : Q := ((((ka * g51) / 3) + ra) / parent50)
theorem parentStep51 :
    (parent51 : Q) = ((min v ((down (grid * (min (g51 - xi) ((2 * g51) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent50 : Q) < (parent51 : Q) ∧
    (parent51 : Q) < (v : Q) := by decide +kernel

def area51 : Q := (((((2 * g51) - debit51) * b) - j) - (2 * xi))
theorem guards51 :
    (parent51 : Q) < (g51 : Q) ∧
    (parent51 : Q) < ((2 * parent50) : Q) ∧
    (g51 : Q) < ((2 * parent50) : Q) ∧
    (area51 : Q) > (xi : Q) ∧
    ((((2 * g51) - debit51) * b) : Q) > (ra : Q) ∧
    (((g51 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g51 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt51 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent50) * b) : Q) > ((2 * pt51) : Q) ∧
    (pt51 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw51 : Q := ((pad + pt51) + ra)
theorem raw51Price :
    (raw51 : Q) = (cap : Q) ∧
    ((cap - raw51) : Q) = (0 : Q) := by decide +kernel

def recognition51 : Q := (pad + pt51)
theorem recognition51Price :
    (recognition51 : Q) < (cap : Q) ∧
    ((cap - recognition51) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w51 : Q := 7937724805070854549165977177910403980715459442141872271333475826739294490398215913214893744
theorem wRounded51 :
    (w51 : Q) = ((up (g51 * eb)) : Q) := by decide +kernel

def wc51 : Q := 4592787500386997245477653084278311701717009187898380932135641960244683525373265824259632922
theorem wcRounded51 :
    (wc51 : Q) = ((up (parent50 * eb)) : Q) := by decide +kernel

def wp51 : Q := 7937724805070854547795289651508640092643053380585968615073448997217477403957370955981313042
theorem wpRounded51 :
    (wp51 : Q) = ((up (parent51 * eb)) : Q) := by decide +kernel

def charge51 : Q := wp51
theorem rounded51 :
    (w51 : Q) > (((max wc51 wp51) + 6) : Q) ∧
    (((max w51 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w51)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w51))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w51 - 1))) - (16 * ((charge51 + mb) + da))) : Q) > ((((hiM + (3 * w51)) + charge51) + 8) : Q) ∧
    ((15 * ((loM + (da * (w51 - 1))) - (16 * ((charge51 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w51)) + charge51) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w51))) / ((3 * da) * wc51)) : Q) < ((pt51 + xi) : Q) ∧
    ((((ka * (height + (da * w51))) / ((3 * da) * wc51)) + (ra * (1 + ((w51 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w51) - charge51) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g52 : Q := ((3 * (((j - ra) * parent51) - ra)) / ka)
def parent52 : Q := (100087013691027490450319 / 100000000000000)
def debit52 : Q := parent52
def pt52 : Q := ((((ka * g52) / 3) + ra) / parent51)
theorem parentStep52 :
    (parent52 : Q) = ((min v ((down (grid * (min (g52 - xi) ((2 * g52) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent51 : Q) < (parent52 : Q) ∧
    (parent52 : Q) < (v : Q) := by decide +kernel

def area52 : Q := (((((2 * g52) - debit52) * b) - j) - (2 * xi))
theorem guards52 :
    (parent52 : Q) < (g52 : Q) ∧
    (parent52 : Q) < ((2 * parent51) : Q) ∧
    (g52 : Q) < ((2 * parent51) : Q) ∧
    (area52 : Q) > (xi : Q) ∧
    ((((2 * g52) - debit52) * b) : Q) > (ra : Q) ∧
    (((g52 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g52 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt52 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent51) * b) : Q) > ((2 * pt52) : Q) ∧
    (pt52 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw52 : Q := ((pad + pt52) + ra)
theorem raw52Price :
    (raw52 : Q) = (cap : Q) ∧
    ((cap - raw52) : Q) = (0 : Q) := by decide +kernel

def recognition52 : Q := (pad + pt52)
theorem recognition52Price :
    (recognition52 : Q) < (cap : Q) ∧
    ((cap - recognition52) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w52 : Q := 13718787359994645722640799979990035011884632892025389885249054955953163640943605215617949130
theorem wRounded52 :
    (w52 : Q) = ((up (g52 * eb)) : Q) := by decide +kernel

def wc52 : Q := 7937724805070854547795289651508640092643053380585968615073448997217477403957370955981313042
theorem wcRounded52 :
    (wc52 : Q) = ((up (parent51 * eb)) : Q) := by decide +kernel

def wp52 : Q := 13718787359994645721269994034269871318025567614034169216568879975871527032860182468940033653
theorem wpRounded52 :
    (wp52 : Q) = ((up (parent52 * eb)) : Q) := by decide +kernel

def charge52 : Q := wp52
theorem rounded52 :
    (w52 : Q) > (((max wc52 wp52) + 6) : Q) ∧
    (((max w52 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w52)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w52))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w52 - 1))) - (16 * ((charge52 + mb) + da))) : Q) > ((((hiM + (3 * w52)) + charge52) + 8) : Q) ∧
    ((15 * ((loM + (da * (w52 - 1))) - (16 * ((charge52 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w52)) + charge52) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w52))) / ((3 * da) * wc52)) : Q) < ((pt52 + xi) : Q) ∧
    ((((ka * (height + (da * w52))) / ((3 * da) * wc52)) + (ra * (1 + ((w52 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w52) - charge52) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g53 : Q := ((3 * (((j - ra) * parent52) - ra)) / ka)
def parent53 : Q := 1073741824
def debit53 : Q := parent53
def pt53 : Q := ((((ka * g53) / 3) + ra) / parent52)
theorem parentStep53 :
    (parent53 : Q) = ((min v ((down (grid * (min (g53 - xi) ((2 * g53) - ((j + (3 * xi)) / b))))) / grid)) : Q) ∧
    (parent52 : Q) < (parent53 : Q) ∧
    (parent53 : Q) = (v : Q) := by decide +kernel

def area53 : Q := (((((2 * g53) - debit53) * b) - j) - (2 * xi))
theorem guards53 :
    (parent53 : Q) < (g53 : Q) ∧
    (parent53 : Q) < ((2 * parent52) : Q) ∧
    (g53 : Q) < ((2 * parent52) : Q) ∧
    (area53 : Q) > (xi : Q) ∧
    ((((2 * g53) - debit53) * b) : Q) > (ra : Q) ∧
    (((g53 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g53 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt53 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent52) * b) : Q) > ((2 * pt53) : Q) ∧
    (pt53 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw53 : Q := ((pad + pt53) + ra)
theorem raw53Price :
    (raw53 : Q) = (cap : Q) ∧
    ((cap - raw53) : Q) = (0 : Q) := by decide +kernel

def recognition53 : Q := (pad + pt53)
theorem recognition53Price :
    (recognition53 : Q) < (cap : Q) ∧
    ((cap - recognition53) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w53 : Q := 23710210582529666458849538083485817363748962516627468121020675795745983098978912148163521820
theorem wRounded53 :
    (w53 : Q) = ((up (g53 * eb)) : Q) := by decide +kernel

def wc53 : Q := 13718787359994645721269994034269871318025567614034169216568879975871527032860182468940033653
theorem wcRounded53 :
    (wc53 : Q) = ((up (parent52 * eb)) : Q) := by decide +kernel

def wp53 : Q := 14717629410407052869562908405170982375428662088436389204075021015316852833757205533850337280
theorem wpRounded53 :
    (wp53 : Q) = ((up (parent53 * eb)) : Q) := by decide +kernel

def charge53 : Q := wp53
theorem rounded53 :
    (w53 : Q) > (((max wc53 wp53) + 6) : Q) ∧
    (((max w53 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w53)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w53))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w53 - 1))) - (16 * ((charge53 + mb) + da))) : Q) > ((((hiM + (3 * w53)) + charge53) + 8) : Q) ∧
    ((15 * ((loM + (da * (w53 - 1))) - (16 * ((charge53 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w53)) + charge53) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w53))) / ((3 * da) * wc53)) : Q) < ((pt53 + xi) : Q) ∧
    ((((ka * (height + (da * w53))) / ((3 * da) * wc53)) + (ra * (1 + ((w53 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w53) - charge53) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

def g54 : Q := ((3 * (((j - ra) * parent53) - ra)) / ka)
def parent54 : Q := v
def debit54 : Q := (2 * v)
def pt54 : Q := ((((ka * g54) / 3) + ra) / parent53)
theorem entryCutoff :
    (parent53 : Q) = (v : Q) ∧
    (parent54 : Q) = (v : Q) ∧
    (debit54 : Q) = ((2 * v) : Q) := by decide +kernel

def area54 : Q := (((((2 * g54) - debit54) * b) - j) - (2 * xi))
theorem guards54 :
    (parent54 : Q) < (g54 : Q) ∧
    (parent54 : Q) < ((2 * parent53) : Q) ∧
    (g54 : Q) < ((2 * parent53) : Q) ∧
    (area54 : Q) > (xi : Q) ∧
    ((((2 * g54) - debit54) * b) : Q) > (ra : Q) ∧
    (((g54 * b) / ka) : Q) > (0 : Q) ∧
    ((15 * (1 + ((g54 * b) * (ka ^ 2)))) : Q) > (33 : Q) ∧
    ((pt54 + xi) : Q) < (((36 * ka) / 25) : Q) ∧
    ((j + xi) : Q) < (((25 * ka) / 12) : Q) ∧
    (((8 * parent53) * b) : Q) > ((2 * pt54) : Q) ∧
    (pt54 : Q) = (((3 * j) / 4) : Q) ∧
    (ra : Q) = ((j / 4) : Q) := by decide +kernel

def raw54 : Q := ((pad + pt54) + ra)
theorem raw54Price :
    (raw54 : Q) = (cap : Q) ∧
    ((cap - raw54) : Q) = (0 : Q) := by decide +kernel

def recognition54 : Q := (pad + pt54)
theorem recognition54Price :
    (recognition54 : Q) < (cap : Q) ∧
    ((cap - recognition54) : Q) = ((5506798949 / 20000000000) : Q) := by decide +kernel

def w54 : Q := 25436511511350281864827524573448115222533820964847489282216000869923958973079564346479244902
theorem wRounded54 :
    (w54 : Q) = ((up (g54 * eb)) : Q) := by decide +kernel

def wc54 : Q := 14717629410407052869562908405170982375428662088436389204075021015316852833757205533850337280
theorem wcRounded54 :
    (wc54 : Q) = ((up (parent53 * eb)) : Q) := by decide +kernel

def wp54 : Q := 14717629410407052869562908405170982375428662088436389204075021015316852833757205533850337280
theorem wpRounded54 :
    (wp54 : Q) = ((up (parent54 * eb)) : Q) := by decide +kernel

def charge54 : Q := (wp54 + wc54)
theorem rounded54 :
    (w54 : Q) > (((max wc54 wp54) + 6) : Q) ∧
    (((max w54 (up (v * eb))) + 3) : Q) < (loM : Q) ∧
    ((((3 * (up (v * eb))) + (2 * w54)) + (100 * mb)) : Q) < (sigma : Q) ∧
    (sigma : Q) < (loM : Q) ∧
    ((2 * (height + (da * w54))) : Q) < ((n - 1) : Q) ∧
    (((loM + (da * (w54 - 1))) - (16 * ((charge54 + mb) + da))) : Q) > ((((hiM + (3 * w54)) + charge54) + 8) : Q) ∧
    ((15 * ((loM + (da * (w54 - 1))) - (16 * ((charge54 + mb) + da)))) : Q) > (((33 * (((hiM + (3 * w54)) + charge54) + 8)) + (32 * da)) : Q) ∧
    (((ka * (height + (da * w54))) / ((3 * da) * wc54)) : Q) < ((pt54 + xi) : Q) ∧
    ((((ka * (height + (da * w54))) / ((3 * da) * wc54)) + (ra * (1 + ((w54 + 1) / loM)))) : Q) < ((j + xi) : Q) ∧
    ((((2 * w54) - charge54) - (up ((j + xi) * scale))) : Q) > ((xi * scale) : Q) := by decide +kernel

theorem leastArea :
    (area02 : Q) ≤ (area01 : Q) ∧
    (area02 : Q) ≤ (area02 : Q) ∧
    (area02 : Q) ≤ (area03 : Q) ∧
    (area02 : Q) ≤ (area04 : Q) ∧
    (area02 : Q) ≤ (area05 : Q) ∧
    (area02 : Q) ≤ (area06 : Q) ∧
    (area02 : Q) ≤ (area07 : Q) ∧
    (area02 : Q) ≤ (area08 : Q) ∧
    (area02 : Q) ≤ (area09 : Q) ∧
    (area02 : Q) ≤ (area10 : Q) ∧
    (area02 : Q) ≤ (area11 : Q) ∧
    (area02 : Q) ≤ (area12 : Q) ∧
    (area02 : Q) ≤ (area13 : Q) ∧
    (area02 : Q) ≤ (area14 : Q) ∧
    (area02 : Q) ≤ (area15 : Q) ∧
    (area02 : Q) ≤ (area16 : Q) ∧
    (area02 : Q) ≤ (area17 : Q) ∧
    (area02 : Q) ≤ (area18 : Q) ∧
    (area02 : Q) ≤ (area19 : Q) ∧
    (area02 : Q) ≤ (area20 : Q) ∧
    (area02 : Q) ≤ (area21 : Q) ∧
    (area02 : Q) ≤ (area22 : Q) ∧
    (area02 : Q) ≤ (area23 : Q) ∧
    (area02 : Q) ≤ (area24 : Q) ∧
    (area02 : Q) ≤ (area25 : Q) ∧
    (area02 : Q) ≤ (area26 : Q) ∧
    (area02 : Q) ≤ (area27 : Q) ∧
    (area02 : Q) ≤ (area28 : Q) ∧
    (area02 : Q) ≤ (area29 : Q) ∧
    (area02 : Q) ≤ (area30 : Q) ∧
    (area02 : Q) ≤ (area31 : Q) ∧
    (area02 : Q) ≤ (area32 : Q) ∧
    (area02 : Q) ≤ (area33 : Q) ∧
    (area02 : Q) ≤ (area34 : Q) ∧
    (area02 : Q) ≤ (area35 : Q) ∧
    (area02 : Q) ≤ (area36 : Q) ∧
    (area02 : Q) ≤ (area37 : Q) ∧
    (area02 : Q) ≤ (area38 : Q) ∧
    (area02 : Q) ≤ (area39 : Q) ∧
    (area02 : Q) ≤ (area40 : Q) ∧
    (area02 : Q) ≤ (area41 : Q) ∧
    (area02 : Q) ≤ (area42 : Q) ∧
    (area02 : Q) ≤ (area43 : Q) ∧
    (area02 : Q) ≤ (area44 : Q) ∧
    (area02 : Q) ≤ (area45 : Q) ∧
    (area02 : Q) ≤ (area46 : Q) ∧
    (area02 : Q) ≤ (area47 : Q) ∧
    (area02 : Q) ≤ (area48 : Q) ∧
    (area02 : Q) ≤ (area49 : Q) ∧
    (area02 : Q) ≤ (area50 : Q) ∧
    (area02 : Q) ≤ (area51 : Q) ∧
    (area02 : Q) ≤ (area52 : Q) ∧
    (area02 : Q) ≤ (area53 : Q) ∧
    (area02 : Q) ≤ (area54 : Q) ∧
    (area02 : Q) = ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem allFirstBands (i : Q) : offset + lastMass/3 + (s-i+1)*unit + i*unit = harvestOne := by
  unfold harvestOne draws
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
  recognition39,
  raw40,
  recognition40,
  raw41,
  recognition41,
  raw42,
  recognition42,
  raw43,
  recognition43,
  raw44,
  recognition44,
  raw45,
  recognition45,
  raw46,
  recognition46,
  raw47,
  recognition47,
  raw48,
  recognition48,
  raw49,
  recognition49,
  raw50,
  recognition50,
  raw51,
  recognition51,
  raw52,
  recognition52,
  raw53,
  recognition53,
  raw54,
  recognition54]
theorem roundMaximum :
    charges.max? = some cap ∧
    charges.count cap = 54 ∧
    (charges.filter (fun price => decide (price < cap))).max? = some harvestOne := by decide +kernel

def oldLo : Q := ((down ((n - 1) / dOld)) - 1)
def oldHi : Q := (n / dOld)
def oldScale : Q := ((dOld * mb) / k)
def pr : Q := ((z * oldHi) / (m ^ 2))
def ch : Q := ((x * oldHi) / (m ^ 2))
def wl : Q := ((h * oldLo) / (m ^ 2))
def wu : Q := ((h * oldHi) / (m ^ 2))
def sqrtOld : Q := 4532966737908119865325820015721120820202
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
    afterShrink 291 e1.floor.toNat = 0 ∧
    0 < afterShrink 290 e1.floor.toNat := by decide +kernel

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
    afterShrink 293 e2.floor.toNat = 0 ∧
    0 < afterShrink 292 e2.floor.toNat := by decide +kernel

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

def moment : Q := ((((327 + 2) + 53) + 10) ^ 3)
def firstBits : Q := (down (x * oldHi))
def secondBits : Q := (eb + (down (shrink * (firstBits - eb))))
theorem localRoots :
    ((((2 * (down (h * oldLo))) - (2 * firstBits)) - secondBits) : Q) > ((((20 * (moment ^ 2)) * dOld) * mb) : Q) ∧
    ((((2 * (up (h * oldHi))) + (10 * mb)) + 4) : Q) < ((3 * (down (x * oldLo))) : Q) ∧
    ((up (z * oldLo)) : Q) > ((up (v * eb)) : Q) ∧
    (sigma : Q) > ((((3 * (up (v * eb))) + (2 * (up (g54 * eb)))) + (((20 * (moment ^ 2)) * da) * mb)) : Q) := by decide +kernel

def yBits : Q := (1 + (up (v * eb)))
def bitCount : Q := 303
def ellScale : Q := 66779051440952176941229210471691892037619743777
theorem ellipticSetup :
    ((2 ^ (303 - 1)) : Q) ≤ (yBits : Q) ∧
    (yBits : Q) < ((2 ^ 303) : Q) ∧
    (((ellScale - 1) ^ 2) : Q) < ((yBits * bitCount) : Q) ∧
    ((yBits * bitCount) : Q) ≤ ((ellScale ^ 2) : Q) ∧
    (yBits : Q) < (n : Q) ∧
    ((ellScale + (up ((101 * ellScale) / 100))) : Q) < ((xi * oldScale) : Q) := by decide +kernel

theorem symbolicBits :
    (((2 ^ 36) / 4) : Q) > ((37 + 3) : Q) ∧
    ((2 ^ 36) : Q) ≥ (64 : Q) ∧
    ((((2 ^ 36) - 59) - 29) : Q) > (6 : Q) ∧
    (((((2 ^ 36) / 2) - 59) - 1) : Q) > (32 : Q) ∧
    (((((2 ^ 36) / 4) - 29) - 3) : Q) > ((24 * m) : Q) ∧
    ((2 * (scalar ^ 2)) : Q) > (1 : Q) ∧
    (((z * lastMass) / k) : Q) < (1 : Q) := by decide +kernel

def bo : Q := (3 / 4)
def ko : Q := (1023 / 1000)
def terminalFast : Q := (131 / 200)
def ee : Q := (70710679 / 100000000)
def xiFast : Q := (1 / 100000000)
def ba : Q := (5277 / 6250)
def privateAux : Q := (110139 / 100000)
def rr : Q := (187 / 200)
def fastCap : Q := (382107 / 200000)
def oldZ : Q := (((3 * ko) * (terminalFast ^ 2)) / 2)
def oldH : Q := (oldZ * ((1 / 2) + (1 / (100 * (2 ^ 18)))))
def oldX : Q := ((64 / 100) * oldH)
def rhoFast : Q := (1 / ((3 * ko) * bo))
def widthFast : Q := (((bo + (rhoFast * ((1 + (2 * oldH)) + (1 / (2 ^ 20))))) + (3 * xiFast)) / ((2 * bo) - (ko / 3)))
def nearFast : Q := (((ko * widthFast) / 3) + (rhoFast * (1 + (2 * oldH))))
def jOld : Q := (((2 * xiFast) + nearFast) + (rhoFast / (2 ^ 20)))
def fastMass : Q := (((6 * ee) * terminalFast) / (2 ^ 18))
def thetaFast : Q := (((2 / 3) - ((fastMass * ((terminalFast / (2 ^ 18)) ^ 2)) * (squares ((2 ^ 18) - 1)))) / (terminalFast ^ 2))
def kFast : Q := (4 / ((3 * ba) * (privateAux - (2 * xiFast))))
def eFast : Q := ((((ba + (1 / ((3 * kFast) * rr))) + (1 / ((3 * kFast) * ba))) / (2 - (kFast / (3 * ba)))) + (1 / (10 ^ 4)))
def vRadFar : Q := (((2 * shrink) * oldX) / (3 * ko))
def upperFar : Q := (4151555874116730638763898043 / 19807040628566084398385987584)
theorem fastBracketFar :
    (((upperFar - (1 / (2 ^ 96))) ^ 2) : Q) ≤ (vRadFar : Q) ∧
    (vRadFar : Q) < ((upperFar ^ 2) : Q) ∧
    ((((2 * xiFast) + ((ko * slope) / (3 * shrink))) + ((201 / 100) * upperFar)) : Q) < (jOld : Q) := by decide +kernel

def vRadTop : Q := ((2 * oldX) / (3 * ko))
def upperTop : Q := (7338983277656962727371683295 / 19807040628566084398385987584)
theorem fastBracketTop :
    (((upperTop - (1 / (2 ^ 96))) ^ 2) : Q) ≤ (vRadTop : Q) ∧
    (vRadTop : Q) < ((upperTop ^ 2) : Q) ∧
    ((((2 * xiFast) + (ko / (3 * (64 / 100)))) + ((2 * ee) * upperTop)) : Q) < (jOld : Q) := by decide +kernel

theorem fastOldMax :
    (((2 * xiFast) + nearFast) : Q) < (jOld : Q) ∧
    ((((2 * xiFast) + ((ko * slope) / (3 * shrink))) + (rhoFast * (1 + (slope * oldX)))) : Q) < (jOld : Q) ∧
    ((((2 * xiFast) + (ko / (3 * (64 / 100)))) + rhoFast) : Q) < (jOld : Q) ∧
    (((xiFast + (thetaFast / 3)) + ((2 * ee) * terminalFast)) : Q) < (jOld : Q) ∧
    (thetaFast : Q) > (0 : Q) := by decide +kernel

def auxScan : Q := ((2 * eFast) + (1 / (10 ^ 5)))
theorem auxScanPrice :
    (auxScan : Q) < (fastCap : Q) ∧
    ((fastCap - auxScan) : Q) = ((86159034052884203623817037 / 46260521578499789825000000000) : Q) := by decide +kernel

def scanAndResample : Q := (max ((2 * eFast) + (1 / (10 ^ 5))) (max ((2 * (955265 / (10 ^ 6))) + (5 / (10 ^ 6))) (94 / 100)))
theorem scanAndResamplePrice :
    (scanAndResample : Q) = (fastCap : Q) ∧
    ((fastCap - scanAndResample) : Q) = (0 : Q) := by decide +kernel

def privateCollection : Q := ((757 / 1000) + (max jOld (max privateAux (max ba (max rr (max (92797 / (10 ^ 5)) ((10030 + 82767) / (10 ^ 5))))))))
theorem privateCollectionPrice :
    (privateCollection : Q) < (fastCap : Q) ∧
    ((fastCap - privateCollection) : Q) = ((2480467388889239 / 5827741286400000000) : Q) := by decide +kernel

def augmentedSolve : Q := (2 * (94 / 100))
theorem augmentedSolvePrice :
    (augmentedSolve : Q) < (fastCap : Q) ∧
    ((fastCap - augmentedSolve) : Q) = ((6107 / 200000) : Q) := by decide +kernel

def productsFast : Q := ((129 / 64) * (94 / 100))
theorem productsFastPrice :
    (productsFast : Q) < (fastCap : Q) ∧
    ((fastCap - productsFast) : Q) = ((6339 / 400000) : Q) := by decide +kernel

theorem variantDebit :
    (fastCap : Q) = ((382107 / 200000) : Q) ∧
    ((cap - fastCap) : Q) = ((7033 / 200000) : Q) ∧
    (scanAndResample : Q) = (fastCap : Q) := by decide +kernel

theorem minimumMean :
    (area02 : Q) = ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area02 : Q) > (0 : Q) ∧
    (area01 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area03 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area04 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area05 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area06 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area07 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area08 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area09 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area10 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area11 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area12 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area13 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area14 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area15 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area16 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area17 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area18 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area19 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area20 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area21 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area22 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area23 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area24 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area25 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area26 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area27 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area28 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area29 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area30 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area31 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area32 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area33 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area34 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area35 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area36 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area37 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area38 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area39 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area40 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area41 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area42 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area43 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area44 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area45 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area46 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area47 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area48 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area49 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area50 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area51 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area52 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area53 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (area54 : Q) ≥ ((20000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem minimumVariance :
    (((((2 * g02) - debit02) * b) - ra) : Q) = ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g02) - debit02) * b) - ra) : Q) > (0 : Q) ∧
    (((((2 * g01) - debit01) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g03) - debit03) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g04) - debit04) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g05) - debit05) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g06) - debit06) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g07) - debit07) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g08) - debit08) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g09) - debit09) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g10) - debit10) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g11) - debit11) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g12) - debit12) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g13) - debit13) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g14) - debit14) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g15) - debit15) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g16) - debit16) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g17) - debit17) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g18) - debit18) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g19) - debit19) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g20) - debit20) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g21) - debit21) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g22) - debit22) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g23) - debit23) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g24) - debit24) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g25) - debit25) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g26) - debit26) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g27) - debit27) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g28) - debit28) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g29) - debit29) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g30) - debit30) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g31) - debit31) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g32) - debit32) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g33) - debit33) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g34) - debit34) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g35) - debit35) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g36) - debit36) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g37) - debit37) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g38) - debit38) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g39) - debit39) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g40) - debit40) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g41) - debit41) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g42) - debit42) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g43) - debit43) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g44) - debit44) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g45) - debit45) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g46) - debit46) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g47) - debit47) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g48) - debit48) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g49) - debit49) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g50) - debit50) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g51) - debit51) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g52) - debit52) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g53) - debit53) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) ∧
    (((((2 * g54) - debit54) * b) - ra) : Q) ≥ ((165203968530000172535463211824521675949984643457613 / 200000000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem minimumDenominator :
    ((g51 - parent51) : Q) = ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g51 - parent51) : Q) > (0 : Q) ∧
    ((g01 - parent01) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g02 - parent02) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g03 - parent03) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g04 - parent04) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g05 - parent05) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g06 - parent06) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g07 - parent07) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g08 - parent08) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g09 - parent09) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g10 - parent10) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g11 - parent11) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g12 - parent12) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g13 - parent13) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g14 - parent14) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g15 - parent15) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g16 - parent16) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g17 - parent17) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g18 - parent18) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g19 - parent19) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g20 - parent20) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g21 - parent21) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g22 - parent22) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g23 - parent23) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g24 - parent24) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g25 - parent25) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g26 - parent26) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g27 - parent27) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g28 - parent28) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g29 - parent29) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g30 - parent30) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g31 - parent31) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g32 - parent32) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g33 - parent33) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g34 - parent34) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g35 - parent35) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g36 - parent36) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g37 - parent37) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g38 - parent38) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g39 - parent39) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g40 - parent40) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g41 - parent41) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g42 - parent42) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g43 - parent43) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g44 - parent44) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g45 - parent45) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g46 - parent46) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g47 - parent47) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g48 - parent48) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g49 - parent49) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g50 - parent50) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g52 - parent52) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g53 - parent53) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) ∧
    ((g54 - parent54) : Q) ≥ ((400000430420396835699083382611771 / 4000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem minimumWidth :
    (((2 * parent00) - g01) : Q) = ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent00) - g01) : Q) > (0 : Q) ∧
    (((2 * parent01) - g02) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent02) - g03) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent03) - g04) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent04) - g05) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent05) - g06) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent06) - g07) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent07) - g08) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent08) - g09) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent09) - g10) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent10) - g11) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent11) - g12) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent12) - g13) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent13) - g14) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent14) - g15) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent15) - g16) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent16) - g17) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent17) - g18) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent18) - g19) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent19) - g20) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent20) - g21) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent21) - g22) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent22) - g23) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent23) - g24) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent24) - g25) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent25) - g26) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent26) - g27) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent27) - g28) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent28) - g29) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent29) - g30) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent30) - g31) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent31) - g32) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent32) - g33) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent33) - g34) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent34) - g35) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent35) - g36) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent36) - g37) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent37) - g38) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent38) - g39) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent39) - g40) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent40) - g41) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent41) - g42) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent42) - g43) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent43) - g44) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent44) - g45) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent45) - g46) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent46) - g47) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent47) - g48) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent48) - g49) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent49) - g50) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent50) - g51) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent51) - g52) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent52) - g53) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) ∧
    (((2 * parent53) - g54) : Q) ≥ ((16955970457887027378954124411 / 20000000000000000000000000000) : Q) := by decide +kernel

theorem minimumParent :
    (((2 * parent12) - parent13) : Q) = ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent12) - parent13) : Q) > (0 : Q) ∧
    (((2 * parent00) - parent01) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent01) - parent02) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent02) - parent03) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent03) - parent04) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent04) - parent05) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent05) - parent06) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent06) - parent07) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent07) - parent08) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent08) - parent09) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent09) - parent10) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent10) - parent11) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent11) - parent12) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent13) - parent14) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent14) - parent15) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent15) - parent16) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent16) - parent17) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent17) - parent18) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent18) - parent19) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent19) - parent20) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent20) - parent21) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent21) - parent22) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent22) - parent23) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent23) - parent24) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent24) - parent25) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent25) - parent26) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent26) - parent27) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent27) - parent28) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent28) - parent29) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent29) - parent30) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent30) - parent31) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent31) - parent32) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent32) - parent33) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent33) - parent34) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent34) - parent35) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent35) - parent36) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent36) - parent37) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent37) - parent38) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent38) - parent39) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent39) - parent40) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent40) - parent41) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent41) - parent42) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent42) - parent43) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent43) - parent44) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent44) - parent45) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent45) - parent46) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent46) - parent47) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent47) - parent48) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent48) - parent49) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent49) - parent50) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent50) - parent51) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent51) - parent52) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent52) - parent53) : Q) ≥ ((87606919156667 / 100000000000000) : Q) ∧
    (((2 * parent53) - parent54) : Q) ≥ ((87606919156667 / 100000000000000) : Q) := by decide +kernel

theorem minimumPoint :
    (((((36 * ka) / 25) - pt01) - xi) : Q) = ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt01) - xi) : Q) > (0 : Q) ∧
    (((((36 * ka) / 25) - pt02) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt03) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt04) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt05) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt06) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt07) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt08) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt09) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt10) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt11) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt12) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt13) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt14) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt15) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt16) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt17) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt18) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt19) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt20) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt21) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt22) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt23) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt24) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt25) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt26) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt27) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt28) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt29) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt30) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt31) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt32) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt33) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt34) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt35) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt36) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt37) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt38) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt39) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt40) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt41) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt42) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt43) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt44) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt45) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt46) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt47) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt48) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt49) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt50) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt51) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt52) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt53) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) ∧
    (((((36 * ka) / 25) - pt54) - xi) : Q) ≥ ((11518656818365753436779420279 / 9299223562052878580000000000) : Q) := by decide +kernel

theorem minimumJoint :
    (((((25 * ka) / 12) - j) - xi) : Q) = ((78911940911589404154984453461 / 41846506029237953610000000000) : Q) ∧
    (((((25 * ka) / 12) - j) - xi) : Q) > (0 : Q) := by decide +kernel

theorem minimumEndpoint :
    (((g01 * b) / ka) : Q) = ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g01 * b) / ka) : Q) > (0 : Q) ∧
    (((g02 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g03 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g04 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g05 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g06 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g07 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g08 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g09 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g10 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g11 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g12 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g13 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g14 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g15 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g16 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g17 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g18 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g19 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g20 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g21 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g22 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g23 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g24 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g25 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g26 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g27 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g28 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g29 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g30 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g31 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g32 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g33 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g34 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g35 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g36 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g37 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g38 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g39 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g40 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g41 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g42 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g43 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g44 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g45 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g46 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g47 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g48 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g49 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g50 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g51 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g52 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g53 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((g54 * b) / ka) : Q) ≥ ((2714024996319616436824068841354354451908869094955060403 / 4000000000000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem minimumPeriod :
    ((((15 * (1 + ((g01 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) = ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g01 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) > (0 : Q) ∧
    ((((15 * (1 + ((g02 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g03 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g04 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g05 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g06 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g07 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g08 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g09 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g10 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g11 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g12 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g13 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g14 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g15 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g16 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g17 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g18 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g19 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g20 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g21 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g22 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g23 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g24 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g25 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g26 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g27 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g28 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g29 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g30 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g31 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g32 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g33 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g34 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g35 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g36 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g37 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g38 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g39 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g40 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g41 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g42 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g43 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g44 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g45 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g46 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g47 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g48 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g49 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g50 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g51 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g52 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g53 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) ∧
    ((((15 * (1 + ((g54 * b) * (ka ^ 2)))) - 33) / (32 * (ka ^ 3))) : Q) ≥ ((8142074988958849310472206524063063355726607284865181209 / 64000000000000000000000000000000000000000000000000000000) : Q) := by decide +kernel

theorem minimumHeight :
    (((15 / 4) - (1 / (ka ^ 3))) : Q) = ((27285975003680383563175931158645645548091130905044939597 / 8000000000000000000000000000000000000000000000000000000) : Q) ∧
    (((15 / 4) - (1 / (ka ^ 3))) : Q) > (0 : Q) := by decide +kernel

theorem minimumMask :
    ((b - ra) : Q) = ((11380005251 / 20000000000) : Q) ∧
    ((b - ra) : Q) > (0 : Q) := by decide +kernel

theorem minimumRadius :
    ((((8 * parent00) * b) - (2 * pt01)) : Q) = ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent00) * b) - (2 * pt01)) : Q) > (0 : Q) ∧
    ((((8 * parent01) * b) - (2 * pt02)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent02) * b) - (2 * pt03)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent03) * b) - (2 * pt04)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent04) * b) - (2 * pt05)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent05) * b) - (2 * pt06)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent06) * b) - (2 * pt07)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent07) * b) - (2 * pt08)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent08) * b) - (2 * pt09)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent09) * b) - (2 * pt10)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent10) * b) - (2 * pt11)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent11) * b) - (2 * pt12)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent12) * b) - (2 * pt13)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent13) * b) - (2 * pt14)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent14) * b) - (2 * pt15)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent15) * b) - (2 * pt16)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent16) * b) - (2 * pt17)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent17) * b) - (2 * pt18)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent18) * b) - (2 * pt19)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent19) * b) - (2 * pt20)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent20) * b) - (2 * pt21)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent21) * b) - (2 * pt22)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent22) * b) - (2 * pt23)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent23) * b) - (2 * pt24)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent24) * b) - (2 * pt25)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent25) * b) - (2 * pt26)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent26) * b) - (2 * pt27)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent27) * b) - (2 * pt28)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent28) * b) - (2 * pt29)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent29) * b) - (2 * pt30)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent30) * b) - (2 * pt31)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent31) * b) - (2 * pt32)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent32) * b) - (2 * pt33)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent33) * b) - (2 * pt34)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent34) * b) - (2 * pt35)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent35) * b) - (2 * pt36)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent36) * b) - (2 * pt37)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent37) * b) - (2 * pt38)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent38) * b) - (2 * pt39)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent39) * b) - (2 * pt40)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent40) * b) - (2 * pt41)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent41) * b) - (2 * pt42)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent42) * b) - (2 * pt43)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent43) * b) - (2 * pt44)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent44) * b) - (2 * pt45)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent45) * b) - (2 * pt46)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent46) * b) - (2 * pt47)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent47) * b) - (2 * pt48)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent48) * b) - (2 * pt49)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent49) * b) - (2 * pt50)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent50) * b) - (2 * pt51)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent51) * b) - (2 * pt52)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent52) * b) - (2 * pt53)) : Q) ≥ ((51026819953 / 10000000000) : Q) ∧
    ((((8 * parent53) * b) - (2 * pt54)) : Q) ≥ ((51026819953 / 10000000000) : Q) := by decide +kernel

theorem printedFieldGuard01 :
    ((((((2 * width) - 1) * b) - nearJoint) - (2 * xi)) : Q) = ((1 / 10000000000) : Q) ∧
    ((((((2 * width) - 1) * b) - nearJoint) - (2 * xi)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard02 :
    (((((2 * width) - 1) * b) - ((1 + (slope * x)) * rho)) : Q) = ((97494447210089860707005992233910810182452119 / 148985323840592511317437643269079040000000000) : Q) ∧
    (((((2 * width) - 1) * b) - ((1 + (slope * x)) * rho)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard03 :
    (((((36 * k) / 25) - nearPoint) - xi) : Q) = ((1669545918633464280308403525369972303774151 / 4655791370018515978669926352158720000000000) : Q) ∧
    (((((36 * k) / 25) - nearPoint) - xi) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard04 :
    (((((25 * k) / 12) - nearJoint) - xi) : Q) = ((55739131836604046594115670365435067 / 55141177867373105192632320000000000) : Q) ∧
    (((((25 * k) / 12) - nearJoint) - xi) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard05 :
    ((b - (rho / v)) : Q) = ((138775637933826254870235551 / 164359859153730105600000000) : Q) ∧
    ((b - (rho / v)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard06 :
    ((width - 1) : Q) = ((14172360591445121340501220366224197 / 93115827400370319573398527043174400) : Q) ∧
    ((width - 1) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard07 :
    ((h - (slope * x)) : Q) = ((22878373116872339690578166683811007 / 85899345920000000000000000000000000) : Q) ∧
    ((h - (slope * x)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard08 :
    (((shrink * (width + ((1 + (2 * h)) / ((k ^ 2) * b)))) - slope) : Q) = ((2620036279890908657761003818561065405464121 / 4916990140978853822869393560061932994560000) : Q) ∧
    (((shrink * (width + ((1 + (2 * h)) / ((k ^ 2) * b)))) - slope) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard09 :
    ((((255 * (1 - h)) - (513 * x)) / 512) : Q) = ((542415594113471166655487394582591 / 439804651110400000000000000000000000) : Q) ∧
    ((((255 * (1 - h)) - (513 * x)) / 512) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard10 :
    (((15 - (33 * x)) / 32) : Q) = ((4665766289248039706806288485287181 / 27487790694400000000000000000000000) : Q) ∧
    (((15 - (33 * x)) / 32) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard11 :
    (((2 * h) - ((2 + shrink) * x)) : Q) = ((1672291658620528717662789788707803 / 10737418240000000000000000000000000) : Q) ∧
    (((2 * h) - ((2 + shrink) * x)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard12 :
    (((1 / 2) - h) : Q) = ((7368999372329176219940642793451 / 85899345920000000000000000000000) : Q) ∧
    (((1 / 2) - h) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard13 :
    (((15 / 4) - ((1 + (2 * h)) / (k ^ 3))) : Q) = ((2233000632009119819455382398330355 / 1119002478853570777055164354265088) : Q) ∧
    (((15 / 4) - ((1 + (2 * h)) / (k ^ 3))) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard14 :
    ((((2 * h) / (k ^ 3)) + ((width * b) / k)) : Q) = ((98084316429571806160171230344770861 / 55905314936258924230963935943065600) : Q) ∧
    ((((2 * h) / (k ^ 3)) + ((width * b) / k)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard15 :
    ((((15 * ((1 + (2 * h)) + ((width * b) * (k ^ 2)))) - 33) / (32 * (k ^ 3))) : Q) = ((379761886696193049141464844730883744229907 / 1343526904574626636774862575490263532175360) : Q) ∧
    ((((15 * ((1 + (2 * h)) + ((width * b) * (k ^ 2)))) - 33) / (32 * (k ^ 3))) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard16 :
    (((2 * slope) - 1) : Q) = ((1 / 50) : Q) ∧
    (((2 * slope) - 1) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard17 :
    ((slope - shrink) : Q) = ((19 / 100) : Q) ∧
    ((slope - shrink) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard18 :
    (((2 * (scalar ^ 2)) - 1) : Q) = ((118904209 / 3125000000000000000) : Q) ∧
    (((2 * (scalar ^ 2)) - 1) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard19 :
    ((z / (m ^ 2)) : Q) = ((2650966762380291299349 / 230584300921369395200000000000000000000) : Q) ∧
    ((z / (m ^ 2)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard20 :
    ((((1 - trim) * z) / (m ^ 2)) : Q) = ((2650966762380291299349 / 123794003928538027489912422400000000000000000000) : Q) ∧
    ((((1 - trim) * z) / (m ^ 2)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard21 :
    ((((trim * z) - h) / (m ^ 2)) : Q) = ((35580673449820552136284209640401 / 6189700196426901374495621120000000000000000000000) : Q) ∧
    ((((trim * z) - h) / (m ^ 2)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard22 :
    ((((2 * h) - z) / (m ^ 2)) : Q) = ((2650966762380291299349 / 3094850098213450687247810560000000000000000000000) : Q) ∧
    ((((2 * h) - z) / (m ^ 2)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard23 :
    (((h - x) / (m ^ 2)) : Q) = ((106742020763012471340178071619647 / 61897001964269013744956211200000000000000000000000) : Q) ∧
    (((h - x) / (m ^ 2)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard24 :
    ((1 - z) : Q) = ((549033237619708700651 / 3200000000000000000000) : Q) ∧
    ((1 - z) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard25 :
    (((trim * z) / (m ^ 2)) : Q) = ((1423226940749827518326871336939 / 123794003928538027489912422400000000000000000000) : Q) ∧
    (((trim * z) / (m ^ 2)) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard26 :
    ((2 - (((2 * s) + 1) * (1 - trim))) : Q) = ((563024961 / 536870912) : Q) ∧
    ((2 - (((2 * s) + 1) * (1 - trim))) : Q) > (0 : Q) := by decide +kernel

theorem printedFieldGuard27 :
    ((z * (trim - ((s / m) ^ 2))) : Q) = ((18158235894500272816367667997386681003 / 230584300921369395200000000000000000000) : Q) ∧
    ((z * (trim - ((s / m) ^ 2))) : Q) > (0 : Q) := by decide +kernel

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
#print axioms topLedgerBracket
#print axioms topLedgerTestPrice
#print axioms topCheckerBracket
#print axioms topCheckerTestPrice
#print axioms topAuditBracket
#print axioms topAuditTestPrice
#print axioms privateGuards
#print axioms drawsPrice
#print axioms harvestOnePrice
#print axioms timerOnePrice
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
#print axioms parentStep39
#print axioms guards39
#print axioms raw39Price
#print axioms recognition39Price
#print axioms wRounded39
#print axioms wcRounded39
#print axioms wpRounded39
#print axioms rounded39
#print axioms parentStep40
#print axioms guards40
#print axioms raw40Price
#print axioms recognition40Price
#print axioms wRounded40
#print axioms wcRounded40
#print axioms wpRounded40
#print axioms rounded40
#print axioms parentStep41
#print axioms guards41
#print axioms raw41Price
#print axioms recognition41Price
#print axioms wRounded41
#print axioms wcRounded41
#print axioms wpRounded41
#print axioms rounded41
#print axioms parentStep42
#print axioms guards42
#print axioms raw42Price
#print axioms recognition42Price
#print axioms wRounded42
#print axioms wcRounded42
#print axioms wpRounded42
#print axioms rounded42
#print axioms parentStep43
#print axioms guards43
#print axioms raw43Price
#print axioms recognition43Price
#print axioms wRounded43
#print axioms wcRounded43
#print axioms wpRounded43
#print axioms rounded43
#print axioms parentStep44
#print axioms guards44
#print axioms raw44Price
#print axioms recognition44Price
#print axioms wRounded44
#print axioms wcRounded44
#print axioms wpRounded44
#print axioms rounded44
#print axioms parentStep45
#print axioms guards45
#print axioms raw45Price
#print axioms recognition45Price
#print axioms wRounded45
#print axioms wcRounded45
#print axioms wpRounded45
#print axioms rounded45
#print axioms parentStep46
#print axioms guards46
#print axioms raw46Price
#print axioms recognition46Price
#print axioms wRounded46
#print axioms wcRounded46
#print axioms wpRounded46
#print axioms rounded46
#print axioms parentStep47
#print axioms guards47
#print axioms raw47Price
#print axioms recognition47Price
#print axioms wRounded47
#print axioms wcRounded47
#print axioms wpRounded47
#print axioms rounded47
#print axioms parentStep48
#print axioms guards48
#print axioms raw48Price
#print axioms recognition48Price
#print axioms wRounded48
#print axioms wcRounded48
#print axioms wpRounded48
#print axioms rounded48
#print axioms parentStep49
#print axioms guards49
#print axioms raw49Price
#print axioms recognition49Price
#print axioms wRounded49
#print axioms wcRounded49
#print axioms wpRounded49
#print axioms rounded49
#print axioms parentStep50
#print axioms guards50
#print axioms raw50Price
#print axioms recognition50Price
#print axioms wRounded50
#print axioms wcRounded50
#print axioms wpRounded50
#print axioms rounded50
#print axioms parentStep51
#print axioms guards51
#print axioms raw51Price
#print axioms recognition51Price
#print axioms wRounded51
#print axioms wcRounded51
#print axioms wpRounded51
#print axioms rounded51
#print axioms parentStep52
#print axioms guards52
#print axioms raw52Price
#print axioms recognition52Price
#print axioms wRounded52
#print axioms wcRounded52
#print axioms wpRounded52
#print axioms rounded52
#print axioms parentStep53
#print axioms guards53
#print axioms raw53Price
#print axioms recognition53Price
#print axioms wRounded53
#print axioms wcRounded53
#print axioms wpRounded53
#print axioms rounded53
#print axioms entryCutoff
#print axioms guards54
#print axioms raw54Price
#print axioms recognition54Price
#print axioms wRounded54
#print axioms wcRounded54
#print axioms wpRounded54
#print axioms rounded54
#print axioms leastArea
#print axioms allFirstBands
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
#print axioms ellipticSetup
#print axioms symbolicBits
#print axioms fastBracketFar
#print axioms fastBracketTop
#print axioms fastOldMax
#print axioms auxScanPrice
#print axioms scanAndResamplePrice
#print axioms privateCollectionPrice
#print axioms augmentedSolvePrice
#print axioms productsFastPrice
#print axioms variantDebit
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
#print axioms printedFieldGuard20
#print axioms printedFieldGuard21
#print axioms printedFieldGuard22
#print axioms printedFieldGuard23
#print axioms printedFieldGuard24
#print axioms printedFieldGuard25
#print axioms printedFieldGuard26
#print axioms printedFieldGuard27
end Round41
