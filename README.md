# The first thirty-five pandigital numbers with divisible proper prefixes

## Original statement

The first $35$ distinct positive integers that are pandigital in some base and whose nonempty proper prefixes are divisible by their lengths in that base are, in increasing order,

$2, 19, 75, 99, 108$  
$135, 228, 2102, 8525, 10535$  
$13685, 13710, 26075, 31835, 44790$  
$203367, 247215, 477543, 518703, 576495$  
$620343, 743823, 3850399, 6996535, 6996871$  
$6996920, 7375543, 8947631, 11128712, 12306056$  
$78473956, 89789620, 156414388, 222029284, 306600196$

## Source or original work

Chai Wah Wu supplied the initial values. Hans Havermann and Giovanni Resta give the extended table, crediting its first part to Wu.

## Definitions and assumptions

Let $b\ge2$ be an integer. Arrange the digits $0,1,\ldots,b-1$ in a list $d_1,\ldots,d_b$, each used exactly once, with $d_1\ne0$. Read from the left in base $b$, setting $P_0=0$ and $P_i=bP_{i-1}+d_i$. Require $i\mid P_i$ for $1\le i\le b-1$. The value is $P_b$. There is no divisibility test at $i=b$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Chai Wah Wu on pandigital numbers with divisibility at every proper prefix

https://raw.githubusercontent.com/oeis/oeisdata/faa633fea89877e0ae9f325dad0f9609bc33431e/seq/A256/A256112.seq

Paper 6b2f13cfd1b735231f1fb049 / 3 / root

SHA-256: e7a6e6299f3f39c05d94327d9de308db395ac821bc40e1a0f58ae4e0a821b467

Chai Wah Wu, OEIS A256112, revision thirty one, lines two through five, the first thirty five values and their definition.

%S A256112 2,19,75,99,108,135,228,2102,8525,10535,13685,13710,26075,31835,44790,
%T A256112 203367,247215,477543,518703,576495,620343,743823,3850399,6996535,
%U A256112 6996871,6996920,7375543,8947631,11128712,12306056,78473956,89789620,156414388,222029284,306600196
%N A256112 Pandigitals in some base b (A061845) with an extra property: each number formed by the first i digits is divisible by i (digits in the pandigital base b) for 1 <= i <= b-1.
