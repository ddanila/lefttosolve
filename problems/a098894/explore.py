"""Check the substitution against the prior-work specialization, without Lean."""
from array import array
from itertools import accumulate
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent


def oeis(seq):
    text = (HERE / 'sources' / f'{seq}-oeis.txt').read_text()
    return [int(n) for line in text.splitlines() if line[:2] in ('%S', '%T', '%U')
            for n in re.findall(r'\d+', line[3:])]


def substitute(word):
    return ''.join('110' if c == '1' else '1' for c in word)


def palindromic_prefixes(word):
    # Borders of word + separator + reverse(word) are exactly palindromic prefixes.
    text = word + '#' + word[::-1]
    pi = array('I', [0]) * len(text)
    for i in range(1, len(text)):
        j = pi[i - 1]
        while j and text[i] != text[j]:
            j = pi[j - 1]
        if text[i] == text[j]:
            j += 1
        pi[i] = j
    result = []
    k = pi[-1]
    while k:
        result.append(k)
        k = pi[k - 1]
    return result[::-1]


def main():
    prev, word = '0', '1'
    iterations = 0
    while len(word) < 1_000_000:
        nxt = substitute(word)
        assert nxt == word * 2 + prev
        assert nxt.startswith(word)
        prev, word = word, nxt
        iterations += 1
    word = word[:1_000_000]
    # Check the linear-time algorithm against literal reversal on a short prefix.
    assert palindromic_prefixes(word[:2000]) == [
        k for k in range(1, 2001) if word[:k] == word[:k][::-1]]
    found = palindromic_prefixes(word)
    ell = {-1: 1, 0: 1}
    lengths = []
    for i in range(1, 30):
        ell[i] = 2 * ell[i - 1] + ell[i - 2]
        lengths.extend(j * ell[i - 1] + ell[i - 2] - 2 for j in (1, 2))
    lengths = lengths[1:]  # discard the empty prefix
    assert found == [n for n in lengths if n <= len(word)]
    source = oeis('a098894')
    assert lengths[:len(source)] == source
    repeated = oeis('a152113')
    assert list(accumulate(repeated)) == lengths[:len(repeated)]
    gaps = [ell[i // 2] for i in range(len(lengths))]
    assert list(accumulate(gaps)) == lengths
    report = dict(prefix_length=len(word), substitution_iterations=iterations,
                  palindromic_prefixes=found, oeis_terms_checked=len(source),
                  a152113_partial_sums_checked=len(repeated),
                  theorem_specialization_lengths=lengths,
                  all_checks_passed=True, lean_proof=False)
    (HERE / 'reviews/enumeration.json').write_text(json.dumps(report, indent=2) + '\n')
    print(f'PASS: {len(found)} palindromic prefixes through 1,000,000 symbols; '
          f'{len(source)} OEIS terms; {len(repeated)} partial sums')


if __name__ == '__main__':
    main()
