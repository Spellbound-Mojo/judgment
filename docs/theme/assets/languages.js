/* A shared code-language preference; all content remains readable without JS. */
(() => {
  const sets = [...document.querySelectorAll('.language-tabs')];
  if (!sets.length) return;
  const languages = ['mojo', 'python'];
  const storageKey = 'judgment-doc-language';
  const preferences = [...document.querySelectorAll('.language-preference')];
  const valid = language => languages.includes(language);
  const tabs = set => [...set.querySelectorAll(':scope > .language-tablist > button')];

  function select(language, source = null, persist = false) {
    if (!valid(language)) return;
    const top = source ? source.getBoundingClientRect().top : null;
    const focusedPanel = document.activeElement.closest('.language-panel');
    document.documentElement.dataset.docLanguage = language;
    for (const set of sets) {
      for (const tab of tabs(set)) {
        const active = tab.dataset.language === language;
        tab.setAttribute('aria-selected', String(active));
        tab.tabIndex = active ? 0 : -1;
        document.getElementById(tab.getAttribute('aria-controls')).hidden = !active;
      }
    }
    for (const preference of preferences) {
      for (const button of preference.querySelectorAll('button')) {
        button.setAttribute('aria-pressed', String(button.dataset.language === language));
      }
    }
    // Another browser tab can change the preference while focus is in a panel.
    if (focusedPanel && focusedPanel.hidden) {
      tabs(focusedPanel.closest('.language-tabs'))
        .find(tab => tab.dataset.language === language).focus({preventScroll: true});
    }
    if (persist) {
      try { localStorage.setItem(storageKey, language); } catch (_) {}
    }
    // Switching earlier examples can change their height. Keep the clicked tab in view.
    if (source) window.scrollBy(0, source.getBoundingClientRect().top - top);
  }

  for (const set of sets) {
    const list = set.querySelector(':scope > .language-tablist');
    list.setAttribute('role', 'tablist');
    list.hidden = false;
    set.dataset.enhanced = 'true';
    const buttons = tabs(set);
    for (const button of buttons) {
      button.setAttribute('role', 'tab');
      const panel = document.getElementById(button.getAttribute('aria-controls'));
      panel.setAttribute('role', 'tabpanel');
      panel.tabIndex = 0;
      button.addEventListener('click', () => select(button.dataset.language, button, true));
      button.addEventListener('keydown', event => {
        let index = buttons.indexOf(button);
        if (event.key === 'ArrowRight') index = (index + 1) % buttons.length;
        else if (event.key === 'ArrowLeft') index = (index + buttons.length - 1) % buttons.length;
        else if (event.key === 'Home') index = 0;
        else if (event.key === 'End') index = buttons.length - 1;
        else return;
        event.preventDefault();
        buttons[index].focus({preventScroll: true});
        select(buttons[index].dataset.language, buttons[index], true);
      });
    }
  }
  for (const preference of preferences) {
    preference.hidden = false;
    for (const button of preference.querySelectorAll('button')) {
      button.addEventListener('click', () => select(button.dataset.language, button, true));
    }
  }
  let language = sets[0].dataset.defaultLanguage || 'mojo';
  try {
    const saved = localStorage.getItem(storageKey);
    if (valid(saved)) language = saved;
  } catch (_) {}
  select(language);

  function revealHash() {
    let id;
    try { id = decodeURIComponent(location.hash.slice(1)); } catch (_) { return; }
    const target = document.getElementById(id);
    const panel = target && target.closest('.language-panel');
    if (panel && panel.hidden) {
      select(panel.dataset.language);
      target.scrollIntoView();
    }
  }
  revealHash();
  window.addEventListener('hashchange', revealHash);
  window.addEventListener('storage', event => {
    if (event.key === storageKey && valid(event.newValue)) select(event.newValue);
  });
})();
